#!/usr/bin/env python3
"""Report per-input medians for matching pairs from run.py."""
import csv
import statistics as stats
import sys
from collections import defaultdict


def load_pairs(path):
    results = defaultdict(dict)
    with open(path, encoding="utf-8", newline="") as f:
        for row in csv.DictReader(f):
            if row["phase"] == "warmup":
                continue
            key = row["corpus"], row["file"]
            pair = int(row["pair"])
            checker = row["checker"]
            if row["phase"] != "sample" or checker not in ("doppio", "tlean"):
                raise ValueError("Unrecognized measurement")
            if int(row["wall_ns"]) <= 0 or int(row["maxrss_kib"]) <= 0:
                raise ValueError("Nonpositive measurement")
            slot = results[key].setdefault(pair, {})
            if checker in slot:
                raise ValueError("Duplicate measurement")
            slot[checker] = row
    if not results:
        raise ValueError("No measurements")
    return results


def summarize(results):
    out = csv.writer(sys.stdout, lineterminator="\n")
    print("corpus,file,pairs,tlean_exit,doppio_exit,tlean_ms,doppio_ms,"
          "tlean_MiB,doppio_MiB,paired_time_ratio,ratio_q1,ratio_q3")
    for (corpus, name), pairs in sorted(results.items()):
        if set(pairs) != set(range(1, len(pairs) + 1)):
            raise ValueError("Nonconsecutive pairs")
        samples = list(pairs.values())
        if len({r["bytes"] for p in samples for r in p.values()}) != 1:
            raise ValueError("Input size changed during run")
        if any(set(p) != {"tlean", "doppio"} or
               {r["order"] for r in p.values()} != {"1", "2"} for p in samples):
            raise ValueError("Bad pairing for " + name)
        verdicts, times, memory = [], [], []
        for checker in ("tlean", "doppio"):
            raw = [p[checker] for p in samples]
            exits = {int(r["exit"]) for r in raw}
            if len(exits) != 1 or not exits <= {0, 1}:
                raise ValueError("Inconsistent verdicts")
            verdicts.append(exits.pop())
            times.append(f'{stats.median(int(r["wall_ns"]) for r in raw) / 1e6:.2f}')
            memory.append(f'{stats.median(int(r["maxrss_kib"]) for r in raw) / 1024:.2f}')
        ratio = q1 = q3 = ""
        if verdicts == [0, 0]:
            ratios = [int(p["tlean"]["wall_ns"]) / int(p["doppio"]["wall_ns"])
                      for p in samples]
            ratio = f"{stats.median(ratios):.3f}"
            if len(ratios) > 1:
                quartiles = stats.quantiles(ratios, method="inclusive")
                q1, q3 = f"{quartiles[0]:.3f}", f"{quartiles[2]:.3f}"
        out.writerow([corpus, name, len(pairs), *verdicts, *times, *memory, ratio, q1, q3])


if __name__ == "__main__":
    if len(sys.argv) != 2:
        sys.exit("Usage: summarize.py FILE.csv")
    summarize(load_pairs(sys.argv[1]))
