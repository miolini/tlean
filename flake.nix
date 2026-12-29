{
  description = "Build TitaniumLEAN from the pinned Lean and LLVM 23 toolchains";

  inputs.nixpkgs.url = "github:NixOS/nixpkgs/nixos-26.11";

  outputs = { nixpkgs, ... }:
    let
      systems = [ "x86_64-linux" "aarch64-linux" ];
    in {
      devShells = nixpkgs.lib.genAttrs systems (system:
        let
          pkgs = nixpkgs.legacyPackages.${system};
          llvm = pkgs.llvmPackages_23;
          tool = package: name: "${pkgs.lib.getBin package}/bin/${name}";
        in {
          default = pkgs.mkShell {
            packages = [ pkgs.elan pkgs.git pkgs.gnumake ];
            # Compile verified IR without the C header flags from the Nix wrapper.
            TLEAN_IR_CLANG = tool llvm.clang-unwrapped "clang";
            LLVM_BIN = pkgs.linkFarm "tlean-llvm-23" {
              mlir-opt = tool llvm.mlir "mlir-opt";
              mlir-translate = tool llvm.mlir "mlir-translate";
              opt = tool llvm.llvm "opt";
              clang = tool llvm.clang "clang";
            };
          };
        });
    };
}
