#!/usr/bin/env python3
"""T-4621 exploratory analysis (not part of the pre-registered verdict): is the search-to-random
ratio described better by log(r)/m alone or by r and m separately?

Input: the T-4621 verifier output (six cells) and the verified T-3592 verifier output (six cells,
two of them shared).  For the ten distinct cells the script fits three linear models by least
squares and prints the residual standard deviation and the fitted difference of each of the three
registered pairs.  Pure stdlib."""
import json
import math
import sys


def solve(A, b):
    """Solve a small square linear system by Gauss-Jordan elimination."""
    n = len(b)
    M_ = [row[:] + [b[i]] for i, row in enumerate(A)]
    for c in range(n):
        p = max(range(c, n), key=lambda i: abs(M_[i][c]))
        M_[c], M_[p] = M_[p], M_[c]
        pv = M_[c][c]
        M_[c] = [v / pv for v in M_[c]]
        for i in range(n):
            if i != c and M_[i][c]:
                f = M_[i][c]
                M_[i] = [v - f * w for v, w in zip(M_[i], M_[c])]
    return [M_[i][n] for i in range(n)]


def fit(cells, feats):
    """Least squares y ~ 1 + feats(cell); returns coefficients, residuals, residual sd."""
    X = [[1.0] + feats(r, m) for r, m, _ in cells]
    y = [v for _, _, v in cells]
    p = len(X[0])
    A = [[sum(row[i] * row[j] for row in X) for j in range(p)] for i in range(p)]
    b = [sum(row[i] * yy for row, yy in zip(X, y)) for i in range(p)]
    beta = solve(A, b)
    res = [yy - sum(bb * xx for bb, xx in zip(beta, row)) for row, yy in zip(X, y)]
    sd = math.sqrt(sum(e * e for e in res) / max(1, len(y) - p))
    return beta, res, sd


def main():
    new = json.loads(open(sys.argv[1]).read().split("ECDLP_RESULT_JSON: ", 1)[1])
    old = json.loads(open(sys.argv[2]).read().split("ECDLP_RESULT_JSON: ", 1)[1])
    cells = {}
    for src in (old, new):
        for k, v in src["cells"].items():
            r, m = k[1:].split("_m")
            cells[(int(r), int(m))] = v["ratio_to_random"]
    data = sorted((r, m, v) for (r, m), v in cells.items())
    print("cells (r, m, log r / m, ratio):")
    for r, m, v in data:
        print("  %5d %2d  %.4f  %.4f" % (r, m, math.log(r) / m, v))
    models = {
        "A: ratio ~ log r / m": lambda r, m: [math.log(r) / m],
        "B: ratio ~ log r + log m": lambda r, m: [math.log(r), math.log(m)],
        "C: ratio ~ log r + m": lambda r, m: [math.log(r), float(m)],
    }
    fits = {}
    for name, feats in models.items():
        beta, res, sd = fit(data, feats)
        fits[name] = (beta, sd)
        print("%-26s coefficients %s  residual sd %.4f  max |residual| %.4f" % (
            name, " ".join("%+.4f" % b for b in beta), sd, max(abs(e) for e in res)))
    pairs = [((16363, 19), (4093, 16)), ((16363, 14), (4093, 12)), ((16363, 9), (4093, 8))]
    print("fitted and observed difference of the registered pairs (larger cell minus smaller cell):")
    for name, feats in models.items():
        beta, sd = fits[name]
        row = []
        for (ra, ma), (rb, mb) in pairs:
            pa = sum(b * x for b, x in zip(beta, [1.0] + feats(ra, ma)))
            pb = sum(b * x for b, x in zip(beta, [1.0] + feats(rb, mb)))
            row.append("%+.4f / %+.4f" % (pa - pb, cells[(ra, ma)] - cells[(rb, mb)]))
        print("  %-26s %s   (fitted / observed)" % (name, "   ".join(row)))


if __name__ == "__main__":
    main()
