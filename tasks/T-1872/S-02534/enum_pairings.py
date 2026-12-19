#!/usr/bin/env python3
"""Fresh enumeration of interval-indecomposable pairings of 2k positions (k=1..7)
by brute force, cross-checked against the convolution recurrence (also N_8)."""
import json

def matchings(n):
    p = [-1] * (2 * n)
    def rec():
        i = 0
        while i < 2 * n and p[i] != -1:
            i += 1
        if i == 2 * n:
            yield tuple(p)
            return
        for j in range(i + 1, 2 * n):
            if p[j] == -1:
                p[i] = j
                p[j] = i
                yield from rec()
                p[i] = -1
                p[j] = -1
    yield from rec()

def indecomposable(p, n):
    m = 2 * n
    for length in range(2, m, 2):
        for l in range(0, m - length + 1):
            r = l + length - 1
            closed = True
            for i in range(l, r + 1):
                if p[i] < l or p[i] > r:
                    closed = False
                    break
            if closed:
                return False
    return True

def main():
    N = {}
    total = {}
    for n in range(1, 8):
        t = 0
        good = 0
        for p in matchings(n):
            t += 1
            if indecomposable(p, n):
                good += 1
        N[n] = good
        total[n] = t
    rec = [0] * 9
    rec[1] = 1
    for n in range(2, 9):
        rec[n] = (n - 1) * sum(rec[k] * rec[n - k] for k in range(1, n))
    out = {
        "N_formula": {str(n): N[n] for n in range(1, 8)},
        "c_pred": {str(n): N[n] / float(2 ** (n - 1)) for n in range(1, 8)},
        "brute_totals": {str(n): total[n] for n in range(1, 8)},
        "N7_is_38232": N[7] == 38232,
        "brute_matches_recurrence": all(N[n] == rec[n] for n in range(1, 8)),
        "N_8_recurrence": rec[8],
        "c_8_pred": rec[8] / 128.0,
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))

if __name__ == "__main__":
    main()
