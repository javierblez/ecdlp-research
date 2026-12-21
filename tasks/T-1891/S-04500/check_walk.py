#!/usr/bin/env python3
"""Independent check of bench_g6.c: replay the walk in pure Python from params.json.

Usage: check_walk.py <trace_file>
Each TRACE line is "TRACE <fold> <step> <x> <y>" for walker 0, printed by the binary. The
replay draws the same xorshift64* sequence (one draw per walker per step, walkers in order),
adds the selected table point in affine coordinates, and applies the G6 fold when fold = 1.
The binary and the parameters select the backend by name: pm uses the pm modulus and points,
montgomery and barrett use the general modulus and points.
"""
import json
import sys

W = 64
J = 16
MASK = (1 << 64) - 1


def rng_next(s):
    s ^= s >> 12
    s ^= (s << 25) & MASK
    s ^= s >> 27
    return s, (s * 2685821657736338715) & MASK


def add(p, A, B):
    x1, y1 = A
    x2, y2 = B
    lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return x3, (lam * (x1 - x3) - y1) % p


def main():
    params = {e["k"]: e for e in json.load(open("params.json"))}
    lines = [l.split() for l in open(sys.argv[1]) if l.startswith("TRACE ")]
    heads = {}
    # The run header lines (binary, k, seed) precede each trace block; they are passed in a side file.
    runs = json.load(open(sys.argv[1] + ".runs.json"))
    i = 0
    checked = 0
    for run in runs:
        e = params[run["k"]]["pm" if run["backend"] == "pm" else "gen"]
        p, w, half = e["p"], e["omega"], (e["p"] - 1) // 2
        table = [tuple(q) for q in e["table"]]
        x0, y0 = e["walkers"][0]
        # The binary runs an untimed warm-up of 64 steps with the seed, then the timed walk with
        # seed + rep (rep = 0 here) from the state reached by the warm-up.
        s = run["seed"] & MASK
        for _ in range(64):
            for walker in range(W):
                s, out = rng_next(s)
                if walker == 0:
                    x0, y0 = add(p, (x0, y0), table[out >> 60])
                    if run["fold"]:
                        x0 = min(x0, w * x0 % p, w * w % p * x0 % p)
                        if y0 > half:
                            y0 = p - y0
        s = run["seed"] & MASK
        for step in range(run["trace_steps"]):
            for walker in range(W):
                s, out = rng_next(s)
                idx = out >> 60
                if walker == 0:
                    x0, y0 = add(p, (x0, y0), table[idx])
                    if run["fold"]:
                        cands = [x0, w * x0 % p, w * w % p * x0 % p]
                        x0 = min(cands)
                        if y0 > half:
                            y0 = p - y0
            f = lines[i]
            assert int(f[1]) == run["fold"] and int(f[2]) == step, (f, run, step)
            assert int(f[3]) == x0 and int(f[4]) == y0, (run, step, f, x0, y0)
            i += 1
            checked += 1
    print(json.dumps({"ok": True, "trace_points_checked": checked, "runs": len(runs)}))


if __name__ == "__main__":
    main()
