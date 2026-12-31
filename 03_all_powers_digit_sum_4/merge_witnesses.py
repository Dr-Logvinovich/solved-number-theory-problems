#!/usr/bin/env python3
"""Merge partial witness CSV files into one sorted, deduplicated complete CSV + SHA-256."""
import csv, hashlib, math, sys
from pathlib import Path

def is_prime(n):
    if n < 2: return False
    for d in range(2, math.isqrt(n) + 1):
        if n % d == 0: return False
    return True

def main():
    if len(sys.argv) < 4:
        print("Usage: python3 merge_witnesses.py <out_complete.csv> <in1.csv> [in2.csv ...]")
        sys.exit(1)
    out_path = Path(sys.argv[1])
    rows = {}
    for in_fn in sys.argv[2:]:
        with open(in_fn, "r", encoding="utf-8", newline="") as f:
            for row in csv.DictReader(f):
                q = int(row["q"])
                if q not in rows:
                    rows[q] = (int(row["M"]), int(row["num_primes"]), row["primes"])
    with open(out_path, "w", encoding="utf-8", newline="") as f:
        f.write("q,M,num_primes,primes\n")
        for q in sorted(rows):
            M, np_, ps = rows[q]
            f.write(f'{q},{M},{np_},"{ps}"\n')
    sha = hashlib.sha256(out_path.read_bytes()).hexdigest()
    expected = [q for q in range(19, 7724) if is_prime(q)]
    missing = [q for q in expected if q not in rows]
    print(f"Merged {len(rows)} unique primes -> {out_path} ({out_path.stat().st_size:,} bytes)")
    print(f"Coverage [19, 7723]: {len(expected) - len(missing)} / {len(expected)} | Missing: {len(missing)} {missing[:20]}")
    print(f"SHA-256: {sha}")

if __name__ == "__main__":
    main()
