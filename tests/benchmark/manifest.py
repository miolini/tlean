#!/usr/bin/env python3
"""Inventory the benchmark files before timing either checker."""
import collections
import csv
import hashlib
import json
import sys
from pathlib import Path


def inventory(directories):
    types = ("def", "thm", "opaque", "inductive", "axiom", "quot")
    out = csv.writer(sys.stdout, lineterminator="\n")
    out.writerow(["corpus", "file", "lean", "format", "lines", "bytes",
                  "def", "thm", "opaque", "inductive_blocks", "axiom", "quot", "sha256"])
    for directory in directories:
        files = sorted(directory.glob("*.ndjson"))
        if not files:
            sys.exit(f"No exports in {directory}")
        for path in files:
            data = path.read_bytes()
            rows = data.splitlines()
            meta = json.loads(rows[0])["meta"]
            counts = collections.Counter(next(iter(json.loads(row))) for row in rows)
            out.writerow([directory.name, path.name, meta["lean"]["version"],
                          meta["format"]["version"], len(rows), len(data),
                          *(counts[key] for key in types), hashlib.sha256(data).hexdigest()])


if __name__ == "__main__":
    if len(sys.argv) < 2:
        sys.exit("Usage: manifest.py DIRECTORY [DIRECTORY...]")
    inventory([Path(arg) for arg in sys.argv[1:]])
