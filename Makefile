SHELL := /usr/bin/env bash
LLVM_BIN ?= $(shell for d in /opt/homebrew/opt/llvm/bin /usr/local/opt/llvm/bin /usr/lib/llvm-23/bin; do if [ -x "$$d/mlir-opt" ]; then echo "$$d"; break; fi; done)
ifeq ($(LLVM_BIN),)
LLVM_BIN := $(patsubst %/,%,$(dir $(shell command -v mlir-opt 2>/dev/null)))
endif
IRONTLA ?= irontla
TLEAN_IR_CLANG ?= $(LLVM_BIN)/clang
TLEAN_IR_OPTFLAGS ?= -O3 -mllvm -inline-threshold=1500
PREFIX ?= /usr/local

.PHONY: all build stage2 verify test audit install clean

all: build

build:
	cd specs/lean && lake build
	./specs/lean/.lake/build/bin/tlean-emit
	"$(LLVM_BIN)/mlir-opt" --verify-diagnostics generated/tlean_kernel.mlir \
	  --convert-scf-to-cf --convert-cf-to-llvm --convert-arith-to-llvm \
	  --finalize-memref-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts \
	  -o generated/tlean_kernel.llvm.mlir
	"$(LLVM_BIN)/mlir-translate" --mlir-to-llvmir generated/tlean_kernel.llvm.mlir -o generated/tlean_kernel.ll
	"$(LLVM_BIN)/opt" -passes=verify generated/tlean_kernel.ll -o /dev/null
	mkdir -p build
	"$(TLEAN_IR_CLANG)" $(TLEAN_IR_OPTFLAGS) -Wno-override-module -Werror -c generated/tlean_kernel.ll -o build/tlean.o
	"$(LLVM_BIN)/clang" -Werror build/tlean.o -o build/tlean

stage2: build
	mkdir -p generated/stage2
	./build/tlean --self-host . generated/stage2/tlean_kernel.mlir
	"$(LLVM_BIN)/mlir-opt" --verify-diagnostics generated/stage2/tlean_kernel.mlir \
	  --convert-scf-to-cf --convert-cf-to-llvm --convert-arith-to-llvm \
	  --finalize-memref-to-llvm --convert-func-to-llvm --reconcile-unrealized-casts \
	  -o generated/stage2/tlean_kernel.llvm.mlir
	"$(LLVM_BIN)/mlir-translate" --mlir-to-llvmir generated/stage2/tlean_kernel.llvm.mlir -o generated/stage2/tlean_kernel.ll
	"$(LLVM_BIN)/opt" -passes=verify generated/stage2/tlean_kernel.ll -o /dev/null
	"$(TLEAN_IR_CLANG)" $(TLEAN_IR_OPTFLAGS) -Wno-override-module -Werror -c generated/stage2/tlean_kernel.ll -o build/tlean_stage2.o
	"$(LLVM_BIN)/clang" -Werror build/tlean_stage2.o -o build/tlean_stage2

verify:
	LLVM_BIN="$(LLVM_BIN)" IRONTLA="$(IRONTLA)" bash tests/run_diff_tests.sh
	bash tests/cli_missing_file.sh

test: verify

audit:
	test -z "$$(git ls-files '*.ll' '*.mlir')"
	cd specs/lean && lake build
	LLVM_BIN="$(LLVM_BIN)" IRONTLA="$(IRONTLA)" bash tests/run_diff_tests.sh
	./build/tlean --self-test

install: build
	install -d "$(DESTDIR)$(PREFIX)/bin"
	install -m 0755 build/tlean "$(DESTDIR)$(PREFIX)/bin/tlean"

clean:
	rm -rf generated build
