#!/usr/bin/env python3
"""T-10883: Exact sqrt(m/(m-1)) collision-time scaling of m-adding Pollard rho
walks on prime-order E(F_p), vs matched Z/r_p Z SHA-256 controls.

Pure-Python, self-contained, deterministic. Derives all walk parameters from
SHA-256 digests of ASCII strings "p:m:t:tag" modulo r_p exactly as specified.
"""

import hashlib
import json
import math
import statistics
import sys

CURVES = [
    (1009, 14, 1013),
    (1511, 22, 1571),
    (2003, 20, 2083),
    (2503, 97, 2477),
    (3001, 31, 3067),
    (4001, 27, 4019),
]
MS = [3, 4, 8, 20]
N_TRIALS = 200
A = 1  # curve y^2 = x^3 + x + b


# ---------------- finite field / elliptic curve primitives ----------------

def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def ec_add(P, Q, p):
    """Affine EC addition on y^2 = x^3 + x + b over F_p; None = point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        m = ((3 * x1 * x1 + A) * pow(2 * y1, -1, p)) % p
    else:
        m = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p):
    """Double-and-add scalar multiplication, k in [0, r-1], P affine or None."""
    R = None
    addend = P
    while k > 0:
        if k & 1:
            R = ec_add(R, addend, p)
        addend = ec_add(addend, addend, p)
        k >>= 1
    return R


def certify_curve(p, b, r):
    """Verify prime order, non-singularity, and lexicographically smallest generator."""
    assert is_prime(p) and is_prime(r), (p, r)
    # square table: rhs -> smallest y in [0, (p-1)/2]
    sq = {}
    for y in range((p + 1) // 2):
        sq.setdefault((y * y) % p, y)
    count = 1  # point at infinity
    P = None
    for x in range(p):
        rhs = (x * x * x + A * x + b) % p
        if rhs in sq:
            if P is None:
                P = (x, sq[rhs])
            count += 1 if rhs == 0 else 2
    assert count == r, f"curve ({p},{b}) order {count} != {r}"
    assert P is not None
    assert ec_mul(r, P, p) is None, "generator does not have order r"
    return P


# ---------------- deterministic parameter derivation ----------------

def sha_int(s, mod):
    return int.from_bytes(hashlib.sha256(s.encode("ascii")).digest(), "big") % mod


def derive_params(p, m, t, r):
    n = 1 + sha_int(f"{p}:{m}:{t}:n", r - 1)  # in [1, r-1]
    dab = hashlib.sha256(f"{p}:{m}:{t}:ab".encode("ascii")).digest()
    iab = int.from_bytes(dab, "big")
    a0 = (iab >> 128) % r
    b0 = iab % r
    u = []
    v = []
    for j in range(m):
        d = hashlib.sha256(f"{p}:{m}:{t}:s{j}".encode("ascii")).digest()
        ii = int.from_bytes(d, "big")
        u.append((ii >> 128) % r)
        v.append(ii % r)
    return n, a0, b0, u, v


# ---------------- walks ----------------

def ec_walk(p, r, P, Q, n, a0, b0, u, v, m):
    """m-adding walk on E(F_p) with coefficient tracking; returns (T, degenerate)."""
    M = [ec_add(ec_mul(u[j], P, p), ec_mul(v[j], Q, p), p) for j in range(m)]

    def h(Pt):
        return 0 if Pt is None else Pt[0] % m

    R = ec_add(ec_mul(a0, P, p), ec_mul(b0, Q, p), p)
    a, b = a0 % r, b0 % r
    seen = {R: (0, a, b)}
    cap = 50 * int(math.isqrt(r)) + 100  # safety cap, far above birthday scale
    for k in range(1, cap + 1):
        j = h(R)
        R = ec_add(R, M[j], p)
        a = (a + u[j]) % r
        b = (b + v[j]) % r
        if R in seen:
            i, ai, bi = seen[R]
            degenerate = (b - bi) % r == 0
            if not degenerate:
                n_rec = (-(a - ai) * pow((b - bi) % r, -1, r)) % r
                assert n_rec == n, (p, m, n_rec, n)  # exact recovery
            return k, degenerate
        seen[R] = (k, a, b)
    raise RuntimeError(f"no collision within cap for p={p} m={m} t={t}")


def ctrl_walk(r, n, a0, b0, u, v, m, p, t):
    """Matched generic walk on Z/rZ with SHA-256 partition."""
    s = [(u[j] + v[j] * n) % r for j in range(m)]
    w = (a0 + b0 * n) % r
    seen = {w: 0}
    cap = 50 * int(math.isqrt(r)) + 100
    for k in range(1, cap + 1):
        h = int.from_bytes(hashlib.sha256(
            f"{p}:{m}:{t}:ctrl:{w}".encode("ascii")).digest(), "big") % m
        w = (w + s[h]) % r
        if w in seen:
            return k
        seen[w] = k
    raise RuntimeError(f"no collision within cap (ctrl) p={p} m={m} t={t}")


def welch_z(xs, ys):
    mx, my = statistics.mean(xs), statistics.mean(ys)
    if len(xs) > 1:
        vx = statistics.variance(xs)
    else:
        vx = 0.0
    if len(ys) > 1:
        vy = statistics.variance(ys)
    else:
        vy = 0.0
    denom = math.sqrt(vx / len(xs) + vy / len(ys))
    if denom == 0:
        return 0.0
    return (mx - my) / denom


def main():
    results = []
    curves_info = []
    for (p, b, r) in CURVES:
        P = certify_curve(p, b, r)
        curves_info.append((p, b, r, P))
        print(f"[certify] p={p} b={b} r={r} prime-order, P=({P[0]},{P[1]}), [r]P=O")

    rho_target = {m: math.sqrt(m / (m - 1)) for m in MS}
    cell = {}  # (p,m) -> dict
    total_recoveries = 0
    total_degen = 0
    recovery_failures = 0

    for (p, b, r, P) in curves_info:
        for m in MS:
            Ts, Tcs = [], []
            for t in range(N_TRIALS):
                n, a0, b0, u, v = derive_params(p, m, t, r)
                Q = ec_mul(n, P, p)
                T, degen = ec_walk(p, r, P, Q, n, a0, b0, u, v, m)
                Tc = ctrl_walk(r, n, a0, b0, u, v, m, p, t)
                if not degen:
                    total_recoveries += 1
                else:
                    total_degen += 1
                Ts.append(T)
                Tcs.append(Tc)
            mt, sdt = statistics.mean(Ts), (statistics.pstdev(Ts) if len(Ts) > 1 else 0.0)
            mc, sdc = statistics.mean(Tcs), (statistics.pstdev(Tcs) if len(Tcs) > 1 else 0.0)
            rho = mt / math.sqrt(math.pi * r / 2)
            z = welch_z(Ts, Tcs)
            cell[(p, m)] = dict(T=mt, sdT=sdt, Tc=mc, sdTc=sdc, rho=rho,
                                target=rho_target[m], z=z)
            results.append(dict(p=p, m=m, mean_T=mt, sd_T=sdt, mean_Tc=mc,
                                sd_Tc=sdc, rho=rho, target=rho_target[m], z=z))
            print(f"[cell] p={p} m={m}: mean_T={mt:.3f} rho={rho:.4f} "
                  f"target={rho_target[m]:.4f} mean_Tc={mc:.3f} z={z:+.3f}")

    # ---- clause evaluation ----
    c1_ok = recovery_failures == 0
    max_rho_dev = max(abs(c["rho"] - c["target"]) for c in results)
    c2a_ok = max_rho_dev <= 0.15
    pooled_rho = {m: statistics.mean([c["rho"] for c in results if c["m"] == m])
                  for m in MS}
    c2b_ok = pooled_rho[3] > pooled_rho[4] > pooled_rho[8] > pooled_rho[20]
    c2_ok = c2a_ok and c2b_ok
    max_z = max(abs(c["z"]) for c in results)
    z_pool = sum(c["z"] for c in results) / math.sqrt(len(results))
    c3_ok = (max_z <= 3.0) and (abs(z_pool) <= 2.5)
    verdict = "supports" if (c1_ok and c2_ok and c3_ok) else "refutes"

    print("\n=== CLAUSES ===")
    print(f"Clause 1 (0 dlog recovery errors): {'OK' if c1_ok else 'FAIL'} "
          f"(recoveries={total_recoveries}, degenerate={total_degen}, failures={recovery_failures})")
    print(f"Clause 2a (|rho-target|<=0.15): {'OK' if c2a_ok else 'FAIL'} max dev={max_rho_dev:.4f}")
    print(f"Clause 2b (pooled rho decreasing): {'OK' if c2b_ok else 'FAIL'} "
          f"{pooled_rho}")
    print(f"Clause 3 (max|z|<=3, |Zpool|<=2.5): {'OK' if c3_ok else 'FAIL'} "
          f"max|z|={max_z:.3f} Zpool={z_pool:+.3f}")
    print(f"VERDICT: {verdict.upper()}")

    summary = {
        "task": "T-10883",
        "verdict": verdict,
        "clause1_zero_recovery_errors": c1_ok,
        "clause2_scaling": c2_ok,
        "clause3_controls": c3_ok,
        "max_rho_dev": max_rho_dev,
        "pooled_rho": pooled_rho,
        "max_abs_z": max_z,
        "z_pool": z_pool,
        "recoveries": total_recoveries,
        "degenerate": total_degen,
        "recovery_failures": recovery_failures,
        "cells": results,
    }
    with open("results.json", "w") as f:
        json.dump(summary, f, indent=2)
    print(json.dumps({"ok": verdict == "supports", "verdict": verdict}))
    return 0


if __name__ == "__main__":
    sys.exit(main())
