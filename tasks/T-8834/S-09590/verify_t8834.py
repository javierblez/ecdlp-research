#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8834:
Invalid-curve small-subgroup key recovery on a 32-bit prime-order j=0 curve
E_b/F_p: y^2 = x^3 + b.

Explicit 32-bit curve:
  p = 2147484331 (prime, p = 7 mod 12)
  b = 243, r = 2147495989 (prime, Hasse-valid unique multiple of r)
  E_243: y^2 = x^3 + 243 has order r.

Invalid curves E_{b'} from the other sextic twist classes with small prime
subgroups q_i <= 5000:
  b'=1  order 2147569788, q=2683
  b'=3  order 2147558131, q=61
  b'=9  order 2147472675, q=307
  b'=27 order 2147398876, q=409
  b'=81 order 2147410533, q=19
The q_i are pairwise coprime and product 390450328111 > r.

A victim that validates no on-curve equation computes [k]P' with the same
short-Weierstrass addition formulas (which depend only on a=0, not b).  We
find explicit points P'_i of exact prime order q_i on E_{b'_i}, simulate
50 seeded secrets k, solve each k mod q_i via BSGS, combine by CRT (since
product > r and 0<k<r), verify exact recovery, and compare total BSGS
steps per recovery against sqrt(pi*r/2).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic check
only; no general ECDLP complexity or security claim.
"""
import json
import math
import random
import sys
import time

P = 2147484331
B = 243
R = 2147495989
SEED = 8834
TRIALS = 50

# (b_invalid, full reliable point-annihilating order, prime subgroup q)
INVALID = (
    (1, 2147569788, 2683),
    (3, 2147558131, 61),
    (9, 2147472675, 307),
    (27, 2147398876, 409),
    (81, 2147410533, 19),
)


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(n):
    n %= P
    if n == 0:
        return 0
    if pow(n, (P - 1) // 2, P) != 1:
        return None
    return pow(n, (P + 1) // 4, P)


def on_curve(Pt, b):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (x * x % P * x + b)) % P == 0


def ec_add(P1, P2):
    """Short-Weierstrass addition for a=0; depends only on p, never on b."""
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1) % P * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) % P * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_neg(Pt):
    return None if Pt is None else (Pt[0], (-Pt[1]) % P)


def ec_mul_unreduced(k, Pt):
    res = None
    addend = Pt
    n = k
    while n > 0:
        if n & 1:
            res = ec_add(res, addend)
        addend = ec_add(addend, addend)
        n >>= 1
    return res


def find_point_of_order(b, order, q):
    need = order // q
    for x in range(1, 1000):
        rhs = (x * x % P * x + b) % P
        y = sqrt_mod(rhs)
        if y is None or y == 0:
            continue
        Q = (x, y)
        if not on_curve(Q, b):
            continue
        Pt = ec_mul_unreduced(need, Q)
        if Pt is None:
            continue
        if ec_mul_unreduced(q, Pt) is None and Pt != (0, 0):
            return Pt
    raise RuntimeError(f"no point of order {q} on b={b}")


def bsgs_prepare(Pt, q):
    m = math.isqrt(q - 1) + 1
    table = {}
    cur = None
    for j in range(m):
        if cur not in table:
            table[cur] = j
        cur = ec_add(cur, Pt)
    factor = ec_neg(ec_mul_unreduced(m, Pt))
    return m, table, factor


def bsgs_solve(Q, q, prep):
    m, table, factor = prep
    gamma = Q
    for i in range(m + 1):
        if gamma in table:
            x = i * m + table[gamma]
            return x % q, i + 1
        gamma = ec_add(gamma, factor)
    raise RuntimeError("BSGS failed")


def crt(residues, moduli):
    M = 1
    for m in moduli:
        M *= m
    x = 0
    for r_i, m_i in zip(residues, moduli):
        Mi = M // m_i
        inv = pow(Mi % m_i, -1, m_i)
        x = (x + r_i * Mi * inv) % M
    return x, M


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime(P)
    r_prime = is_prime(R)
    smooth = (4 * 0 + 27 * B * B) % P != 0
    # Hasse interval uniqueness of multiple r around p+1.
    root = math.isqrt(P)
    hasse_lo = P + 1 - 2 * (root + 1)
    hasse_hi = P + 1 + 2 * (root + 1)
    hasse_ok = (hasse_lo <= R <= hasse_hi and 2 * R > hasse_hi)
    if not (p_prime and r_prime and smooth and hasse_ok):
        violations += 1

    # Certify E_b(F_p) has prime order r via basepoint of order r.
    G = None
    for x in range(1, 200):
        rhs = (x * x % P * x + B) % P
        y = sqrt_mod(rhs)
        if y is not None and y != 0:
            G = (x, y)
            break
    g_on = G is not None and on_curve(G, B)
    rG = ec_mul_unreduced(R, G) if G is not None else None
    rm1G = ec_mul_unreduced(R - 1, G) if G is not None else None
    g_order_ok = (rG is None and rm1G == ec_neg(G))
    if not (g_on and g_order_ok):
        violations += 1

    invalid_data = []
    product_q = 1
    for b_inv, order, q in INVALID:
        q_prime = is_prime(q)
        order_div = (order % q == 0)
        # verify a full-order point annihilates order and find q-torsion
        pt_q = find_point_of_order(b_inv, order, q)
        exact_q = (
            on_curve(pt_q, b_inv)
            and ec_mul_unreduced(q, pt_q) is None
            and ec_mul_unreduced(q - 1, pt_q) == ec_neg(pt_q)
            and pt_q is not None
        )
        not_on_valid = ((pt_q[1] ** 2 - (pt_q[0] ** 3 + B)) % P != 0)
        # locate one full-order witness Q with [order]Q = O
        qw = None
        for x in range(1, 300):
            y = sqrt_mod((x * x % P * x + b_inv) % P)
            if y is not None and y != 0:
                qw = (x, y)
                break
        full_order_annihilates = (
            qw is not None and ec_mul_unreduced(order, qw) is None
        )
        if not (q_prime and order_div and exact_q and not_on_valid
                and full_order_annihilates):
            violations += 1
        invalid_data.append({
            "b": b_inv,
            "order": order,
            "q": q,
            "point": pt_q,
            "prep": bsgs_prepare(pt_q, q),
        })
        product_q *= q

    pairwise_coprime = True
    qs = [d["q"] for d in invalid_data]
    for i in range(len(qs)):
        for j in range(i + 1, len(qs)):
            if math.gcd(qs[i], qs[j]) != 1:
                pairwise_coprime = False
    product_ok = product_q > R
    if not (pairwise_coprime and product_ok):
        violations += 1

    rng = random.Random(SEED)
    total_solved = 0
    total_bsgs_steps = 0
    max_bsgs_steps = 0
    min_bsgs_steps = 10**9
    giant_sum = [0] * len(invalid_data)
    bsgs_trials = 0
    all_verify_ok = True

    for _ in range(TRIALS):
        k_true = rng.randrange(1, R)
        residues = []
        moduli = []
        steps_this = 0
        for idx, d in enumerate(invalid_data):
            b_inv = d["b"]
            pt = d["point"]
            q = d["q"]
            Q = ec_mul_unreduced(k_true, pt)
            if not on_curve(Q, b_inv):
                violations += 1
                all_verify_ok = False
            prep = d["prep"]
            k_i, giants = bsgs_solve(Q, q, prep)
            giant_sum[idx] += giants
            if ec_mul_unreduced(k_i, pt) != Q:
                violations += 1
                all_verify_ok = False
            residues.append(k_i)
            moduli.append(q)
            steps_this += prep[0] + giants
            bsgs_trials += 1
        k_rec, M = crt(residues, moduli)
        if M != product_q:
            violations += 1
        if k_rec == k_true and ec_mul_unreduced(k_rec, G) == ec_mul_unreduced(k_true, G):
            total_solved += 1
        else:
            violations += 1
            all_verify_ok = False
        total_bsgs_steps += steps_this
        max_bsgs_steps = max(max_bsgs_steps, steps_this)
        min_bsgs_steps = min(min_bsgs_steps, steps_this)

    mean_bsgs_steps = total_bsgs_steps / TRIALS
    rho_steps = math.sqrt(math.pi * R / 2.0)
    speedup = rho_steps / mean_bsgs_steps
    supported = (
        violations == 0
        and total_solved == TRIALS
        and all_verify_ok
        and product_ok
        and pairwise_coprime
    )

    print("| i | b' | q_i | full order | baby steps | mean giant steps |", file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---:|", file=sys.stderr)
    for idx, d in enumerate(invalid_data):
        m = d["prep"][0]
        print(
            f"| {idx} | {d['b']} | {d['q']} | {d['order']} | {m} | "
            f"{giant_sum[idx] / TRIALS:.3f} |",
            file=sys.stderr,
        )
    print(
        f"Total BSGS steps/recovery mean={mean_bsgs_steps:.3f} "
        f"min={min_bsgs_steps} max={max_bsgs_steps} "
        f"speedup_vs_sqrt(pi*r/2)={speedup:.3f}",
        file=sys.stderr,
    )

    out = {
        "task": "T-8834",
        "seed": SEED,
        "p": P,
        "p_hex": hex(P),
        "b": B,
        "r": R,
        "r_hex": hex(R),
        "p_prime_ok": p_prime,
        "r_prime_ok": r_prime,
        "hasse_unique_order_ok": hasse_ok,
        "g_on_curve_ok": g_on,
        "g_order_unreduced_ok": g_order_ok,
        "invalid_curves_count": len(invalid_data),
        "product_q_hex": hex(product_q),
        "product_q_gt_r_ok": product_ok,
        "pairwise_coprime_ok": pairwise_coprime,
        "trials": TRIALS,
        "total_recovered_ok": total_solved,
        "mean_total_bsgs_steps_per_recovery": round(mean_bsgs_steps, 4),
        "max_total_bsgs_steps_per_recovery": max_bsgs_steps,
        "min_total_bsgs_steps_per_recovery": min_bsgs_steps,
        "sqrt_pi_r_over_2": round(rho_steps, 4),
        "speedup_vs_sqrt_pi_r_over_2": round(speedup, 4),
        "no_general_ecdlp_break_claim": True,
        "hypothesis_verdict": "verified" if supported else "falsified",
        "violations": violations,
        "ok": supported,
    }
    for idx, d in enumerate(invalid_data):
        out[f"i{idx}_b"] = d["b"]
        out[f"i{idx}_q"] = d["q"]
        out[f"i{idx}_order"] = d["order"]
        out[f"i{idx}_baby_steps"] = d["prep"][0]
        out[f"i{idx}_mean_giant_steps"] = round(giant_sum[idx] / TRIALS, 4)
        out[f"i{idx}_point_x"] = d["point"][0]
        out[f"i{idx}_point_y"] = d["point"][1]
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8834 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
