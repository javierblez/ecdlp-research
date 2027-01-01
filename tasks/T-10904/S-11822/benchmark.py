#!/usr/bin/env python3
"""
R1123 Step 3: deterministic PCS benchmark for the serial / zero-filtering collapse.

Curve (general prime field, j not in {0, 1728}):
    E/F_p : y^2 = x^3 + a*x + b,  p = 10007, a = -30, b = 13
    r = 10141 (prime), P = (0, 1932) has order r, and the selected target is Q = [n]P.
(The task's illustrative p=10007, a=1, b=3 has #E=10092=2^2*3*29^2, so it has no
prime subgroup near 10^4; this curve keeps p=10007 and has prime order 10141.)

The benchmark simulates van Oorschot-Wiener parallel collision search (PCS):
  * M walkers in lockstep; each step advances every walker once, so T_el is the
    number of global steps and W_par = M * T_el is the exact total parallel work.
  * Distinguished points use the x-coordinate predicate x mod D == 0 (low-bit
    predicate for D in {1,4,16}); D = 1 is zero filtering (every point is a DP).
  * For M >= 2 the walkers are affine walks aP + bQ with deterministic
    s-adding steps S_i = u_i P + v_i Q (v_i != 0), so a collision between two
    walkers yields an exact relation for n = log_P(Q).
  * M = 1 is the serial degenerate case: one s-adding walk of multiples of P
    searches for the fixed target Q (one collision partner), recovering n.

All arithmetic is exact over F_p and Z/rZ; every recovered n is checked by
Q == [n]P.  The script is deterministic (fixed seeds) and runs well under 90 s.
"""

import json
import random
import sys
from math import isqrt

# ---------------------------------------------------------------------------
# Curve parameters (verified inline below)
# ---------------------------------------------------------------------------
P = 10007
A = -30
B = 13
R = 10141
POINT_P = (0, 1932)
N_TARGET = 2391


def is_prime(n: int) -> bool:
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


def inv(x: int, mod: int) -> int:
    return pow(x % mod, -1, mod)


def add(Pt, Qt):
    """Affine addition on y^2 = x^3 + A*x + B over F_p.  None is the identity."""
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * inv(2 * y1, P) % P
    else:
        lam = (y2 - y1) * inv((x2 - x1) % P, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def mul(Pt, k: int):
    if Pt is None:
        return None
    k %= R
    if k == 0:
        return None
    Rlt = None
    while k:
        if k & 1:
            Rlt = add(Rlt, Pt)
        Pt = add(Pt, Pt)
        k >>= 1
    return Rlt


def curve_order() -> int:
    """Exact #E(F_p) by direct enumeration (p ~ 10^4, fast)."""
    cnt = 1  # point at infinity
    for x in range(P):
        rhs = (x * x * x + A * x + B) % P
        ls = pow(rhs, (P - 1) // 2, P)
        if ls == 0:
            cnt += 1
        elif ls == 1:
            cnt += 2
    return cnt


# ---------------------------------------------------------------------------
# PCS runners
# ---------------------------------------------------------------------------
def pcs_affine_clean(M: int, D: int, seed: int, max_steps: int):
    """M affine walkers aP + bQ with deterministic s-adding steps (explicit)."""
    rng = random.Random(seed)
    walkers = []
    used = set()
    while len(walkers) < M:
        u = rng.randrange(R)
        v = rng.randrange(1, R)
        a0 = rng.randrange(R)
        b0 = rng.randrange(R)
        key = (u, v, a0, b0)
        if key in used:
            continue
        S = add(mul(POINT_P, u), mul(Q, v))
        if S is None:
            continue
        used.add(key)
        pt = add(mul(POINT_P, a0), mul(Q, b0))
        if pt is None:
            continue
        walkers.append({"a": a0, "b": b0, "u": u, "v": v, "S": S, "pt": pt})

    table = {}
    np_dp = 0

    def try_collision(pt, a, b):
        nonlocal np_dp
        if pt is None:
            return None
        if pt[0] % D != 0:
            return None
        np_dp += 1
        if pt in table:
            a2, b2 = table[pt]
            da = (a - a2) % R
            db = (b - b2) % R
            if db != 0:
                n = (-da * inv(db, R)) % R
                if mul(POINT_P, n) == Q:
                    return n
                # otherwise this is a spurious/uninformative relation; keep going
            return None
        table[pt] = (a, b)
        return None

    for w in walkers:
        n = try_collision(w["pt"], w["a"], w["b"])
        if n is not None:
            return True, 0, 0, np_dp, n, 0

    for step in range(1, max_steps + 1):
        for w in walkers:
            w["pt"] = add(w["pt"], w["S"])
            w["a"] = (w["a"] + w["u"]) % R
            w["b"] = (w["b"] + w["v"]) % R
            n = try_collision(w["pt"], w["a"], w["b"])
            if n is not None:
                return True, step, M * step, np_dp, n, step
    return False, max_steps, M * max_steps, np_dp, None, None


def pcs_serial(M: int, D: int, seed: int, max_steps: int):
    """M = 1 serial degenerate PCS: one s-adding walk of multiples of P, target Q."""
    assert M == 1
    rng = random.Random(seed)
    a0 = rng.randrange(1, R)
    pt = mul(POINT_P, a0)
    a = a0
    table = {}
    np_dp = 0

    def note_dp(pt, a):
        nonlocal np_dp
        if pt is None:
            return
        if pt[0] % D == 0:
            np_dp += 1
            if pt not in table:
                table[pt] = a

    if pt == Q:
        note_dp(pt, a)
        return True, 0, 0, np_dp, a % R, 0
    note_dp(pt, a)

    for step in range(1, max_steps + 1):
        pt = add(pt, POINT_P)
        a = (a + 1) % R
        if pt == Q:
            note_dp(pt, a)
            return True, step, step, np_dp, a % R, step
        note_dp(pt, a)
    return False, max_steps, max_steps, np_dp, None, None


def run_config(M: int, D: int, trials: int, max_steps: int):
    successes = 0
    recoveries = []
    tel_list = []
    wpar_list = []
    ndp_list = []
    for t in range(trials):
        seed = 100003 + 7919 * t + M * 131 + D
        if M == 1:
            ok, tel, wpar, ndp, n, _ = pcs_serial(M, D, seed, max_steps)
        else:
            ok, tel, wpar, ndp, n, _ = pcs_affine_clean(M, D, seed, max_steps)
        if ok:
            assert mul(POINT_P, n) == Q, "recovered n failed Q == [n]P"
            successes += 1
            recoveries.append(n)
        tel_list.append(tel)
        wpar_list.append(wpar)
        ndp_list.append(ndp)
    return {
        "M": M,
        "D": D,
        "trials": trials,
        "successes": successes,
        "mean_tel": round(sum(tel_list) / len(tel_list), 3),
        "mean_wpar": round(sum(wpar_list) / len(wpar_list), 3),
        "mean_ndp": round(sum(ndp_list) / len(ndp_list), 3),
        "wpar_over_sqrt_r": round(
            (sum(wpar_list) / len(wpar_list)) / (R ** 0.5), 4
        ),
        "all_recovered": successes == trials,
    }


def main():
    # Inline verification of curve admissibility and prime order r.
    assert is_prime(P), "p must be prime"
    assert is_prime(R), "r must be prime"
    assert (4 * A ** 3 + 27 * B ** 2) % P != 0, "curve is singular"
    N = curve_order()
    assert N % R == 0, "r must divide #E(F_p)"
    assert mul(POINT_P, R) is None, "P must have order dividing r"
    assert POINT_P is not None, "P must be non-identity"
    assert mul(POINT_P, 1) is not None
    # r is prime, so R*P = O and P != O implies ord(P) = R.
    global Q
    Q = mul(POINT_P, N_TARGET)
    assert Q is not None and mul(POINT_P, N_TARGET) == Q

    print("R1123 PCS serial / zero-filtering benchmark")
    print(f"curve: p={P}, a={A}, b={B}, #E={N}, r={R} (prime), P={POINT_P}, n={N_TARGET}")
    print(f"admissibility: 4a^3+27b^2 mod p = {(4*A**3+27*B**2) % P} != 0")
    print(f"order check: r*P = {mul(POINT_P, R)} (None = infinity), P != O")
    print()

    configs = [(M, D) for M in (1, 2, 4, 8) for D in (1, 4, 16)]
    trials = 5
    max_steps_affine = 20000
    max_steps_serial = R + 1000
    rows = []
    for M, D in configs:
        row = run_config(M, D, trials, max_steps_serial if M == 1 else max_steps_affine)
        rows.append(row)
        print(
            f"M={M:2d} D={D:2d} | trials={row['trials']:2d} "
            f"success={row['successes']:2d} | "
            f"T_el(mean)={row['mean_tel']:9.1f} | "
            f"W_par=M*T_el(mean)={row['mean_wpar']:9.1f} | "
            f"W_par/sqrt(r)={row['wpar_over_sqrt_r']:8.3f} | "
            f"N_DP(mean)={row['mean_ndp']:9.1f} | "
            f"all_recovered={row['all_recovered']}"
        )

    all_ok = all(r["all_recovered"] for r in rows)
    total_success = sum(r["successes"] for r in rows)
    total_trials = sum(r["trials"] for r in rows)
    print()
    print(f"total exact recoveries: {total_success}/{total_trials}")
    print(f"all configurations recovered: {all_ok}")
    # Sanity: total parallel work must respect the Omega(sqrt(r)) floor in every run.
    floor_ok = all(r["mean_wpar"] >= 0.5 * R ** 0.5 for r in rows)
    print(f"Omega(sqrt(r)) total-work floor (W_par >= 0.5*sqrt(r)): {floor_ok}")

    result = {
        "ok": bool(all_ok and floor_ok),
        "curve": {"p": P, "a": A, "b": B, "order": N, "r": R, "P": POINT_P,
                  "n": N_TARGET, "Q": Q},
        "configs": rows,
        "total_successes": total_success,
        "total_trials": total_trials,
        "all_recovered": bool(all_ok),
        "floor_ok": bool(floor_ok),
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, separators=(",", ":")), flush=True)


if __name__ == "__main__":
    main()