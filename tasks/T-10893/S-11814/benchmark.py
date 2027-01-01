#!/usr/bin/env python3
"""
Deterministic pure-Python benchmark for ECDLP.R1122.H3:
Cheon auxiliary-input algorithm vs safe-prime and standard BSGS.

Scope: explicit prime-order short Weierstrass curves
    E / F_p : y^2 = x^3 + a x + b,   p > 3 prime,
with certified prime order r = #E(F_p) and a base point P of order r.

For each curve and fixed deterministic target scalars n in [1, r-1], the
script builds Q = [n]P and (for Cheon configurations) the auxiliary input
R = [n^d mod r]P, recovers n from (P, Q, R, r, d), and verifies both
n_recovered == n and Q == [n_recovered]P.  Exact affine group-operation
counts are accumulated for every affine addition/doubling actually executed.

Configurations:
  * smooth r - 1: two-stage Cheon with d near sqrt(r) and d near r^(1/3),
    plus plain BSGS (no auxiliary input, d = 1);
  * safe-prime r = 2q + 1 (q prime): Cheon with d = 2, plus plain BSGS.

Pure Python standard library only; deterministic; runtime is about 1 second.
"""

import hashlib
import json
import math


# ----------------------------------------------------------------------------
# Number theory helpers
# ----------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    f = 5
    while f * f <= n:
        if n % f == 0 or n % (f + 2) == 0:
            return False
        f += 6
    return True


def factor(n: int) -> dict:
    fac = {}
    d = 2
    while d * d <= n:
        while n % d == 0:
            fac[d] = fac.get(d, 0) + 1
            n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        fac[n] = fac.get(n, 0) + 1
    return fac


def divisors(fac: dict) -> list:
    ds = [1]
    for p, e in fac.items():
        ds = [d * p ** k for d in ds for k in range(e + 1)]
    return sorted(ds)


def ceil_sqrt(n: int) -> int:
    s = math.isqrt(n)
    return s if s * s == n else s + 1


def primitive_root(r: int) -> int:
    fac = factor(r - 1)
    primes = list(fac.keys())
    for g in range(2, r):
        if all(pow(g, (r - 1) // q, r) != 1 for q in primes):
            return g
    raise ValueError("no primitive root found")


def choose_divisor(r: int, target: float) -> int:
    ds = divisors(factor(r - 1))
    cand = [d for d in ds if 1 < d < r - 1]
    return min(cand, key=lambda d: abs(math.log(d / target)))


# ----------------------------------------------------------------------------
# Elliptic-curve arithmetic with exact operation counters
# ----------------------------------------------------------------------------

def ec_add(P, Q, a: int, p: int, cnt: dict):
    """Affine point addition/doubling; None is the point at infinity."""
    if P is None:
        return Q
    if Q is None:
        return P
    cnt["group_ops"] += 1
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        cnt["inversions"] += 1
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        cnt["inversions"] += 1
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_mul(k: int, P, a: int, p: int, r: int, cnt: dict):
    """Binary double-and-add scalar multiplication for k mod r."""
    if P is None:
        return None
    k %= r
    if k == 0:
        return None
    cnt["scalar_muls"] += 1
    res = None
    base = P
    while k > 0:
        if k & 1:
            res = ec_add(res, base, a, p, cnt)
        k >>= 1
        if k:
            base = ec_add(base, base, a, p, cnt)
    return res


def on_curve(P, a: int, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


# ----------------------------------------------------------------------------
# Standard BSGS (d = 1, no auxiliary input)
# ----------------------------------------------------------------------------

def bsgs_recover(P, Q, r: int, a: int, p: int):
    cnt = {"group_ops": 0, "scalar_muls": 0, "inversions": 0}
    m = ceil_sqrt(r)

    # Baby steps: [j]P for j = 0 .. m-1, built by repeated addition.
    table = {}
    cur = None
    for j in range(m):
        table[cur] = j
        if j != m - 1:
            cur = ec_add(cur, P, a, p, cnt)
    baby_ops = cnt["group_ops"]

    # Giant step [m]P and its negative.
    step = ec_mul(m, P, a, p, r, cnt)
    neg_step = ec_neg(step, p)
    step_ops = cnt["group_ops"] - baby_ops

    gamma = Q
    found = None
    giant_ops = 0
    before = cnt["group_ops"]
    for i in range(m + 1):
        if gamma in table:
            found = i * m + table[gamma]
            break
        gamma = ec_add(gamma, neg_step, a, p, cnt)
    giant_ops = cnt["group_ops"] - before

    if found is None or found >= r:
        raise ValueError("BSGS failed")
    stats = {
        "group_ops": cnt["group_ops"],
        "scalar_muls": cnt["scalar_muls"],
        "inversions": cnt["inversions"],
        "baby_entries": m,
        "giant_steps": i,
        "baby_ops": baby_ops,
        "step_ops": step_ops,
        "giant_ops": giant_ops,
    }
    return found, stats


# ----------------------------------------------------------------------------
# Cheon two-stage recovery with auxiliary input R = [n^d]P
# ----------------------------------------------------------------------------

def cheon_recover(P, Q, R, r: int, d: int, a: int, p: int):
    assert (r - 1) % d == 0
    cnt = {"group_ops": 0, "scalar_muls": 0, "inversions": 0}
    g = primitive_root(r)
    dp = (r - 1) // d

    # ---- Stage 1: find k1 in [0, dp) with R = [g^(d*k1)] P ----
    t0 = cnt["group_ops"]
    m1 = ceil_sqrt(dp)
    table1 = {}
    for u in range(m1):
        coeff = pow(g, (d * u) % (r - 1), r)
        Pt = ec_mul(coeff, P, a, p, r, cnt)
        table1[Pt] = u
    stage1_baby = cnt["group_ops"] - t0
    stage1_giant_start = cnt["group_ops"]
    step1 = pow(g, (d * m1) % (r - 1), r)
    inv_step1 = pow(step1, r - 2, r)
    fac1 = 1
    k1 = None
    nv1 = (dp + m1 - 1) // m1
    v1 = 0
    for v in range(nv1 + 1):
        Pt = ec_mul(fac1, R, a, p, r, cnt)
        if Pt in table1:
            u = table1[Pt]
            cand = u + v * m1
            if cand < dp:
                k1 = cand
                v1 = v
                break
        fac1 = (fac1 * inv_step1) % r
    if k1 is None:
        raise ValueError("Cheon stage 1 failed")
    stage1_giant = cnt["group_ops"] - stage1_giant_start

    # ---- Stage 2: find k2 in [0, d) with Q' = [g^(dp*k2)] P ----
    t2 = cnt["group_ops"]
    gk1 = pow(g, k1, r)
    inv_gk1 = pow(gk1, r - 2, r)
    Qp = ec_mul(inv_gk1, Q, a, p, r, cnt)
    base2 = pow(g, dp % (r - 1), r)
    m2 = ceil_sqrt(d)
    table2 = {}
    for u in range(m2):
        coeff = pow(base2, u, r)
        Pt = ec_mul(coeff, P, a, p, r, cnt)
        table2[Pt] = u
    step2 = pow(base2, m2, r)
    inv_step2 = pow(step2, r - 2, r)
    fac2 = 1
    k2 = None
    nv2 = (d + m2 - 1) // m2
    v2 = 0
    for v in range(nv2 + 1):
        Pt = ec_mul(fac2, Qp, a, p, r, cnt)
        if Pt in table2:
            u = table2[Pt]
            cand = u + v * m2
            if cand < d:
                k2 = cand
                v2 = v
                break
        fac2 = (fac2 * inv_step2) % r
    if k2 is None:
        raise ValueError("Cheon stage 2 failed")
    stage2_ops = cnt["group_ops"] - t2

    n_rec = (gk1 * pow(base2, k2, r)) % r
    stats = {
        "group_ops": cnt["group_ops"],
        "scalar_muls": cnt["scalar_muls"],
        "inversions": cnt["inversions"],
        "stage1_baby_entries": m1,
        "stage1_giant_steps": v1 + 1,
        "stage2_baby_entries": m2,
        "stage2_giant_steps": v2 + 1,
        "stage1_baby_ops": stage1_baby,
        "stage1_giant_ops": stage1_giant,
        "stage2_ops": stage2_ops,
    }
    return n_rec, stats


# ----------------------------------------------------------------------------
# Curve certification and benchmark driver
# ----------------------------------------------------------------------------

CURVES = [
    # label, category, p, a, b, r, P
    ("smooth_10", "smooth", 1009, 25, 42, 1033, (0, 767)),
    ("smooth_12", "smooth", 3001, 16, 27, 2971, (0, 2744)),
    ("smooth_13", "smooth", 8009, 16, 27, 7867, (1, 2893)),
    ("smooth_15", "smooth", 20021, 208, 347, 20011, (1, 3466)),
    ("smooth_30k", "smooth", 30011, 184, 307, 29717, (1, 8648)),
    ("safe_10", "safe_prime", 1009, 43, 72, 983, (0, 393)),
    ("safe_12", "safe_prime", 3019, 136, 227, 3023, (0, 2569)),
    ("safe_13", "safe_prime", 8017, 73, 122, 8039, (1, 14)),
    ("safe_15", "safe_prime", 20089, 202, 337, 20183, (0, 6196)),
    ("safe_30k", "safe_prime", 30133, 16, 27, 30203, (0, 4573)),
]

TRIALS_PER_CONFIG = 3


def certify_curve(label, p, a, b, r, P):
    assert is_prime(p) and p > 3, (label, "p not prime > 3")
    assert is_prime(r), (label, "r not prime")
    assert (4 * pow(a, 3, p) + 27 * pow(b, 2, p)) % p != 0, (label, "singular")
    assert on_curve(P, a, b, p) and P is not None, (label, "P not on curve")
    zero = {"group_ops": 0, "scalar_muls": 0, "inversions": 0}
    assert ec_mul(r, P, a, p, r, zero) is None, (label, "[r]P != O")
    # Hasse certification: #E <= p + 1 + 2*sqrt(p) < 2r and r | #E,
    # hence #E = r (prime-order curve).
    assert 2 * r > p + 1 + 2 * (math.isqrt(p) + 1), (label, "Hasse bound")
    return True


def fixed_scalar(label: str, config: str, trial: int, r: int) -> int:
    msg = f"R1122|{label}|{config}|{trial}".encode()
    h = int.from_bytes(hashlib.sha256(msg).digest()[:8], "big")
    return 1 + (h % (r - 1))


def summarize(trials: list) -> dict:
    out = {}
    for cat in ("smooth", "safe_prime"):
        for cfg in sorted({t["config"] for t in trials if t["category"] == cat}):
            group = [t for t in trials if t["category"] == cat and t["config"] == cfg]
            if not group:
                continue
            ops = [t["group_ops"] for t in group]
            key = f"{cat}:{cfg}"
            out[key] = {
                "trials": len(group),
                "verified": sum(1 for t in group if t["verified"]),
                "d_mean": round(sum(t["d"] for t in group) / len(group), 3),
                "avg_group_ops": round(sum(ops) / len(ops), 2),
                "min_group_ops": min(ops),
                "max_group_ops": max(ops),
                "avg_scalar_muls": round(
                    sum(t["scalar_muls"] for t in group) / len(group), 2),
                "avg_group_ops_over_sqrt_r": round(
                    sum(t["group_ops"] / math.sqrt(t["r"]) for t in group)
                    / len(group), 3),
            }
    return out


def main() -> None:
    # ---- 1. Exact arithmetic audit of the Lean H3/balance inequalities ----
    audit_checks = 0
    for r in range(0, 101):
        for w1 in range(0, 13):
            for w2 in range(0, 13):
                for w in range(w1 + w2, w1 + w2 + 4):
                    # H3_zero_aux: d = 1, r <= 1 * W1^2, W1 + W2 <= W => r <= W^2.
                    if r <= w1 * w1 and w1 + w2 <= w:
                        assert r <= w * w
                        audit_checks += 1
            for wsyn in range(0, 13):
                for wch in range(0, 8):
                    for wtot in range(wsyn + wch, wsyn + wch + 3):
                        # H3_syn: r <= W_syn^2 and W_syn + W_cheon <= W_tot.
                        if r <= wsyn * wsyn and wsyn + wch <= wtot:
                            assert r <= wtot * wtot
                            audit_checks += 1

    # ---- 2. Certify curves ----
    for label, cat, p, a, b, r, P in CURVES:
        certify_curve(label, p, a, b, r, P)

    # ---- 3. Run deterministic benchmarks ----
    trials = []
    for label, cat, p, a, b, r, P in CURVES:
        fac = factor(r - 1)
        if cat == "smooth":
            configs = [
                ("cheon_d_sqrt", choose_divisor(r, math.sqrt(r))),
                ("cheon_d_cbrt", choose_divisor(r, r ** (1.0 / 3.0))),
                ("bsgs_d1", 1),
            ]
        else:
            # Safe prime r = 2q + 1: d = 2 is the proper divisor.
            assert is_prime((r - 1) // 2)
            configs = [("cheon_d2", 2), ("bsgs_d1", 1)]

        for cfg, d in configs:
            for trial in range(TRIALS_PER_CONFIG):
                n_true = fixed_scalar(label, cfg, trial, r)
                zero = {"group_ops": 0, "scalar_muls": 0, "inversions": 0}
                Q = ec_mul(n_true, P, a, p, r, zero)
                setup_ops = zero["group_ops"]

                if cfg == "bsgs_d1":
                    n_rec, stats = bsgs_recover(P, Q, r, a, p)
                    aux_ops = 0
                    actual_d = 1
                else:
                    R = ec_mul(pow(n_true, d, r), P, a, p, r, zero)
                    aux_ops = zero["group_ops"] - setup_ops
                    n_rec, stats = cheon_recover(P, Q, R, r, d, a, p)
                    actual_d = d

                chk = {"group_ops": 0, "scalar_muls": 0, "inversions": 0}
                Q_check = ec_mul(n_rec, P, a, p, r, chk)
                verified = (n_rec == n_true) and (Q_check == Q) and on_curve(Q, a, b, p)
                assert verified, (label, cfg, trial, n_true, n_rec)

                rec = {
                    "curve": label,
                    "category": cat,
                    "p": p,
                    "a": a,
                    "b": b,
                    "r": r,
                    "r_bits": r.bit_length(),
                    "config": cfg,
                    "d": actual_d,
                    "trial": trial,
                    "n_true": n_true,
                    "n_recovered": n_rec,
                    "verified": verified,
                    "setup_ops": setup_ops,
                    "aux_setup_ops": aux_ops,
                    "group_ops": stats["group_ops"],
                    "scalar_muls": stats["scalar_muls"],
                    "inversions": stats["inversions"],
                    "sqrt_r": round(math.sqrt(r), 4),
                }
                rec.update({k: v for k, v in stats.items()
                            if k not in ("group_ops", "scalar_muls", "inversions")})
                trials.append(rec)

    summary = summarize(trials)
    result = {
        "ok": True,
        "audit_checks": audit_checks,
        "curves_certified": len(CURVES),
        "trials_total": len(trials),
        "trials_verified": sum(1 for t in trials if t["verified"]),
        "all_verified": all(t["verified"] for t in trials),
        "summary": summary,
        "trials": trials,
    }
    print(json.dumps(result, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
