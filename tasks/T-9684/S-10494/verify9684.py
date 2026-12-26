#!/usr/bin/env python3
"""T-9684: 3-term relation yield of Legendre-filtered x-interval factor bases.

Curves E_i: y^2 = x^3 + x + b_i over F_{p_i}, prime order r_i.
F_QR / F_NQR = affine points with 0 < x < floor(p/5) and Legendre(x/p) = +1 / -1.
R3(F) = |{(P1,P2) in F x F : P1+P2 in F}|, eta = R3 / (|F|^3 / r).
Exact R3 via discrete-log indices w.r.t. a generator and cyclic convolution
computed as a 16-bit-limb big-integer polynomial square (coefficients <= |F|
< 2^16, so no limb carry). Cross-checked by brute-force point addition on E1.
Baselines: T=20 random negation-symmetric subsets of equal size per filter,
sampling |F|/2 distinct occurring x-coordinates; single random.Random(20261226)
stream, curves in order E1..E4, QR baselines then NQR baselines per curve.
z = (eta - mu) / sigma with sigma the sample standard deviation (ddof=1).
"""
import json, math, random

CURVES = [(4001, 1, 27, 4019), (8009, 1, 77, 7919),
          (12007, 1, 28, 12043), (16001, 1, 26, 15859)]
T = 20
SEED = 20261226


def is_prime(n):
    if n < 2:
        return False
    i = 2
    while i * i <= n:
        if n % i == 0:
            return n == i
        i += 1 if i == 2 else 2
    return True


def add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def legendre(x, p):
    v = pow(x % p, (p - 1) // 2, p)
    return 0 if v == 0 else (1 if v == 1 else -1)


def r3_from_indices(idxs, r):
    """|{(i,j) in F^2 : (i+j) mod r in F}| by cyclic convolution."""
    F = set(idxs)
    assert len(F) < 65536
    poly = 0
    for i in F:
        poly |= 1 << (16 * i)
    sq = poly * poly
    total = 0
    for s in F:
        c = (sq >> (16 * s)) & 0xFFFF
        if s + r < 2 * r:
            c += (sq >> (16 * (s + r))) & 0xFFFF
        total += c
    return total


def main():
    rng = random.Random(SEED)
    out_curves = []
    n_pass = 0
    for ci, (p, a, b, r) in enumerate(CURVES, 1):
        assert is_prime(p) and is_prime(r)
        # enumerate affine points via square table
        sq = {}
        for y in range(p):
            sq.setdefault(y * y % p, []).append(y)
        pts = []
        xs = []
        for x in range(p):
            rhs = (x * x * x + a * x + b) % p
            ys = sq.get(rhs, [])
            if ys:
                xs.append(x)
                for y in ys:
                    pts.append((x, y))
        assert len(pts) + 1 == r, (ci, len(pts) + 1, r)
        assert all(y != 0 for _, y in pts)  # odd prime order: no 2-torsion
        # generator = first affine point (r prime); index map point -> k
        G = pts[0]
        index = {}
        cur = None
        for k in range(r):
            if cur is not None:
                index[cur] = k
            cur = add(cur, G, p, a)
        assert cur is None and len(index) == r - 1
        x_to_idxs = {}
        for (x, y) in pts:
            x_to_idxs.setdefault(x, []).append(index[(x, y)])
        assert all(len(v) == 2 for v in x_to_idxs.values())
        M = p // 5
        row = {"curve": f"E{ci}", "p": p, "a": a, "b": b, "r": r, "M": M,
               "order": len(pts) + 1}
        for name, sgn in (("QR", 1), ("NQR", -1)):
            F = [index[pt] for pt in pts if 0 < pt[0] < M
                 and legendre(pt[0], p) == sgn]
            assert len(F) % 2 == 0
            R3 = r3_from_indices(F, r)
            eta = R3 / (len(F) ** 3 / r)
            if ci == 1:
                # brute-force cross-check with explicit point addition
                Fpts = [pt for pt in pts if 0 < pt[0] < M
                        and legendre(pt[0], p) == sgn]
                Fset = set(Fpts)
                brute = sum(1 for P1 in Fpts for P2 in Fpts
                            if add(P1, P2, p, a) in Fset)
                assert brute == R3, (name, brute, R3)
            base_etas = []
            for _ in range(T):
                chosen_x = rng.sample(xs, len(F) // 2)
                B = [i for x in chosen_x for i in x_to_idxs[x]]
                assert len(B) == len(F)
                base_etas.append(r3_from_indices(B, r) / (len(F) ** 3 / r))
            mu = sum(base_etas) / T
            sigma = math.sqrt(sum((e - mu) ** 2 for e in base_etas) / (T - 1))
            z = (eta - mu) / sigma if sigma > 0 else 0.0
            row[name] = {"size": len(F), "R3": R3, "eta": round(eta, 6),
                         "baseline_mu": round(mu, 6),
                         "baseline_sigma": round(sigma, 6),
                         "baseline_etas": [round(e, 6) for e in base_etas],
                         "z": round(z, 4)}
        row["max_z"] = max(row["QR"]["z"], row["NQR"]["z"])
        row["pass"] = row["max_z"] >= 3.0
        n_pass += row["pass"]
        out_curves.append(row)
    verdict = "CONFIRMED" if n_pass >= 3 else "REFUTED"
    res = {"curves": out_curves, "curves_passing": n_pass,
           "threshold_curves_needed": 3, "verdict": verdict,
           "T": T, "seed": SEED, "violations": 0}
    print("ECDLP_RESULT_JSON " + json.dumps(res))
    print(json.dumps({"ok": True}))


if __name__ == "__main__":
    main()
