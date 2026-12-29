#!/usr/bin/env python3
"""Time two existing checker executables on the same files under Linux."""
import csv
import os
import sys
import time


def measure(command):
    redirect = [(os.POSIX_SPAWN_OPEN, 1, os.devnull, os.O_WRONLY, 0),
                (os.POSIX_SPAWN_DUP2, 1, 2)]
    start = time.monotonic_ns()
    pid = os.posix_spawn(command[0], command, os.environ, file_actions=redirect)
    _, status, usage = os.wait4(pid, 0)
    elapsed = time.monotonic_ns() - start
    return (os.waitstatus_to_exitcode(status), elapsed,
            round(1e6 * usage.ru_utime), round(1e6 * usage.ru_stime),
            usage.ru_maxrss)


def benchmark(tlean, doppio, directories, pairs):
    if not sys.platform.startswith("linux") or pairs < 1:
        sys.exit("Use Linux with PAIRS >= 1. Peak RSS is recorded in KiB.")
    for executable in (tlean, doppio):
        if not os.access(executable, os.X_OK):
            sys.exit("Missing executable: " + executable)
    runs = []
    seen = set()
    for directory in directories:
        corpus = os.path.basename(os.path.normpath(directory))
        if corpus in seen:
            sys.exit("Duplicate corpus label: " + corpus)
        seen.add(corpus)
        files = sorted(n for n in os.listdir(directory) if n.endswith(".ndjson"))
        if not files:
            sys.exit("No input .ndjson files in " + directory)
        runs.extend((corpus, directory, name) for name in files)
    out = csv.writer(sys.stdout, lineterminator="\n")
    print("corpus,file,bytes,phase,pair,order,checker,exit,wall_ns,user_us,system_us,maxrss_kib")
    verdicts = {}
    # Two warm-up pairs per input. Reverse the order within each successive pair.
    for i in range(-2, pairs):
        for j, (corpus, directory, name) in enumerate(runs):
            path = os.path.join(directory, name)
            size = os.stat(path).st_size
            commands = [("tlean", [tlean, "--check-export", path]),
                        ("doppio", [doppio, path])]
            if (i + j) % 2:
                commands.reverse()
            for order, (checker, command) in enumerate(commands, 1):
                result = measure(command)
                out.writerow([corpus, name, size, "warmup" if i < 0 else "sample",
                              i + 1, order, checker, *result])
                sys.stdout.flush()
                verdict = result[0]
                key = (path, checker)
                if (verdict not in (0, 1) or
                        verdicts.setdefault(key, verdict) != verdict):
                    sys.exit("Unexpected or inconsistent exit: " + repr((key, verdict)))
                if name in ("wrongBody.ndjson", "wrongSum.ndjson") and verdict != 1:
                    sys.exit(checker + " did not reject " + name)


if __name__ == "__main__":
    if len(sys.argv) < 4:
        sys.exit("Usage: run.py TLEAN DOPPIO DIRECTORY [DIRECTORY...]")
    benchmark(sys.argv[1], sys.argv[2], sys.argv[3:], int(os.getenv("PAIRS", "12")))
