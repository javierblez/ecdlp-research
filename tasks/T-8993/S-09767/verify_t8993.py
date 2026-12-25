#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8993:
Invalid-curve small-subgroup key recovery on a NIST-form a = -3 curve
over a 32-bit prime p > 2^31 in at most 6 invalid-curve queries.

Explicit witness (found deterministically by Shanks-Mestre point counting):
  p = 2147483659 (prime, > 2^31, p = 3 mod 4)
  main curve E_97 : y^2 = x^3 - 3*x + 97, prime order
      r = 2147490413
  four invalid curves b' != 97 with rational points G_i of exact prime
  orders q_i <= 5000:
      b'=1, q=2089, b'=3, q=211, b'=4, q=607, b'=5, q=3259
  pairwise-coprime product q_i = 871954747927 > r.

The verifier certifies p and r prime, Hasse uniqueness plus unreduced
[r]P = O for E_97, each invalid point G_i on E_{b'} with [q_i]G_i = O,
pairwise coprimality and product > r.  It then simulates the shared
a = -3 scalar-multiplication oracle on 50 seeded secrets k in [0, r),
recovers k mod q_i by BSGS on each invalid curve, recombines by CRT,
checks 50/50 exact k, and compares total BSGS steps per recovery with
sqrt(pi*r/2).

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite invalid-curve oracle model verification only; no general ECDLP
complexity or deployed-curve security claim.
"""
import json
import math
import random
import sys
import time

SEED = 8993
N_SECRETS = 50
P = 2147483659
A = P - 3  # a = -3 mod p
B_MAIN = 97
R_MAIN = 2147490413
HASSE_H = math.isqrt(4 * P)
HASSE_LO = P + 1 - HASSE_H
HASSE_HI = P + 1 + HASSE_H

# (b', q, Gx, Gy)
INVALID = (
    (1, 2089, 951969321, 2083072356),
    (3, 211, 909568435, 1150617329),
    (4, 607, 1392379637, 1291602973),
    (5, 3259, 603629242, 414975522),
)


def is_prime_trial(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def ec_neg(Pt, p):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def ec_add(Pt1, Pt2, p, a):
    """Short-Weierstrass addition using only a (independent of b)."""
    if Pt1 is None:
        return Pt2
    if Pt2 is None:
        return Pt1
    x1, y1 = Pt1
    x2, y2 = Pt2
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k, Pt, p, a):
    if k == 0 or Pt is None:
        return None
    if k < 0:
        Pt = ec_neg(Pt, p)
        k = -k
    res = None
    cur = Pt
    m = k
    while m > 0:
        if m & 1:
            res = ec_add(res, cur, p, a)
        cur = ec_add(cur, cur, p, a)
        m >>= 1
    return res


def on_curve(Pt, p, a, b):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def sqrt_mod_p3(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    y = pow(n, (p + 1) // 4, p)
    if y * y % p != n:
        return None
    return min(y, p - y)


def find_main_point(p, a, b):
    for x in range(1, 200):
        rhs = (pow(x, 3, p) + a * x + b) % p
        y = sqrt_mod_p3(rhs, p)
        if y is not None and y != 0:
            return (x, y)
    return None


def bsgs_mod_q(Q, G, q, p, a):
    """Solve [k]G=Q in prime order q subgroup. Returns (k, steps, setup, giant)."""
    m = math.isqrt(q)
    if m * m < q:
        m += 1
    # baby table jG for j=0..m-1
    baby = {}
    cur = None
    baby_steps = 0
    for j in range(m):
        if cur not in baby:
            baby[cur] = j
        if j + 1 < m:
            cur = ec_add(cur, G, p, a)
            baby_steps += 1
    # giant step: Q - i*(mG)
    mG = ec_mul_unreduced(m, G, p, a)
    setup_steps = 2 * m.bit_length()  # approximate/count scalar bits below
    # exact count scalar mul group operations would be implementation-dependent;
    # use explicit addition/doubling count function instead.
    setup_steps = 0
    res = None
    cur_pt = G
    mm = m
    while mm > 0:
        if mm & 1:
            res = ec_add(res, cur_pt, p, a)
            setup_steps += 1
        mm >>= 1
        if mm > 0:
            cur_pt = ec_add(cur_pt, cur_pt, p, a)
            setup_steps += 1
    neg_mG = ec_neg(mG, p)
    gamma = Q
    giant_steps = 0
    for i in range(m + 1):
        if gamma in baby:
            k = (i * m + baby[gamma]) % q
            if ec_mul_unreduced(k, G, p, a) == Q:
                return k, baby_steps + setup_steps + giant_steps, baby_steps, setup_steps, giant_steps
        gamma = ec_add(gamma, neg_mG, p, a)
        giant_steps += 1
    return None, baby_steps + setup_steps + giant_steps, baby_steps, setup_steps, giant_steps


def crt_pair(r1, m1, r2, m2):
    inv = pow(m1, -1, m2)
    t = ((r2 - r1) * inv) % m2
    x = r1 + m1 * t
    return x % (m1 * m2), m1 * m2


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime_trial(P)
    r_prime = is_prime_trial(R_MAIN)
    p_gt_2p31 = P > (1 << 31)
    disc_main = (4 * pow(A, 3, P) + 27 * B_MAIN * B_MAIN) % P
    main_nonsing = disc_main != 0
    trace = P + 1 - R_MAIN
    hasse_ok = (HASSE_LO <= R_MAIN <= HASSE_HI and
                2 * R_MAIN > P + 1 + HASSE_H)
    main_pt = find_main_point(P, A, B_MAIN)
    main_pt_on_curve = main_pt is not None and on_curve(main_pt, P, A, B_MAIN)

    # Unreduced order certification on main curve.
    rP = ec_mul_unreduced(R_MAIN, main_pt, P, A) if main_pt else "bad"
    rP_ok = (main_pt is not None and rP is None)
    rm1P = ec_mul_unreduced(R_MAIN - 1, main_pt, P, A) if main_pt else "bad"
    rm1P_ok = (main_pt is not None and
               rm1P == ec_neg(main_pt, P))
    if not p_prime:
        violations += 1
    if not r_prime:
        violations += 1
    if not p_gt_2p31:
        violations += 1
    if not (main_nonsing and hasse_ok and main_pt_on_curve and rP_ok and rm1P_ok):
        violations += 1

    invalid_info = []
    all_invalid_ok = True
    all_q_prime = True
    all_q_le_5000 = True
    all_g_order_q = True
    all_g_on_invalid = True
    all_q_coprime = True
    product_q = 1
    for idx, (bp, q, gx, gy) in enumerate(INVALID):
        G = (gx % P, gy % P)
        q_prime = is_prime_trial(q)
        q_le_5000 = (q <= 5000)
        bp_nonsing = ((4 * pow(A, 3, P) + 27 * bp * bp) % P) != 0
        bp_diff = (bp != B_MAIN)
        g_on = on_curve(G, P, A, bp)
        qG = ec_mul_unreduced(q, G, P, A)
        qG_ok = (qG is None and G is not None)
        # Since q is prime and G != O, [q]G=O certifies exact order q.
        gm1G = ec_mul_unreduced(q - 1, G, P, A)
        gm1_ok = (gm1G == ec_neg(G, P))
        ok_i = (q_prime and q_le_5000 and bp_nonsing and bp_diff
                and g_on and qG_ok and gm1_ok)
        if not q_prime:
            all_q_prime = False
        if not q_le_5000:
            all_q_le_5000 = False
        if not (g_on and bp_nonsing and bp_diff):
            all_g_on_invalid = False
        if not (qG_ok and gm1_ok):
            all_g_order_q = False
        if not ok_i:
            all_invalid_ok = False
            violations += 1
        product_q *= q
        invalid_info.append({
            "idx": idx, "bprime": bp, "q": q, "G": G,
            "q_prime": q_prime, "q_le_5000": q_le_5000,
            "bp_nonsing": bp_nonsing, "bp_diff": bp_diff,
            "G_on_curve": g_on, "qG_ok": qG_ok, "qm1G_ok": gm1_ok,
            "ok": ok_i,
        })

    # Pairwise coprimality of q_i.
    qs = [item["q"] for item in invalid_info]
    for i in range(len(qs)):
        for j in range(i + 1, len(qs)):
            if math.gcd(qs[i], qs[j]) != 1:
                all_q_coprime = False
    product_gt_r = (product_q > R_MAIN)
    curves_le_6 = (len(INVALID) <= 6)
    if not (all_q_coprime and product_gt_r and curves_le_6):
        violations += 1
    if not (all_q_prime and all_q_le_5000 and all_g_order_q
            and all_g_on_invalid and all_invalid_ok):
        violations += 1

    # Simulate 50 seeded secrets and recover via invalid-curve BSGS + CRT.
    rng = random.Random(SEED)
    recoveries_ok = 0
    secrets_ok = 0
    step_totals = []
    max_giant_steps = 0
    max_baby_steps = 0
    max_setup_steps = 0
    per_q_ok = {q: 0 for q in qs}
    for trial in range(N_SECRETS):
        k = rng.randrange(0, R_MAIN)
        residues = []
        moduli = []
        q_steps_total = 0
        for bp, q, gx, gy in INVALID:
            G = (gx % P, gy % P)
            # Shared a-only scalar multiplication oracle on invalid curve.
            # Q = O is a valid oracle output when k == 0 (mod q).
            Q = ec_mul_unreduced(k, G, P, A)
            if not on_curve(Q, P, A, bp):
                violations += 1
                continue
            k_rec, steps, baby_s, setup_s, giant_s = bsgs_mod_q(Q, G, q, P, A)
            q_steps_total += steps
            if baby_s > max_baby_steps:
                max_baby_steps = baby_s
            if setup_s > max_setup_steps:
                max_setup_steps = setup_s
            if giant_s > max_giant_steps:
                max_giant_steps = giant_s
            if k_rec is not None and k_rec == (k % q):
                per_q_ok[q] += 1
            else:
                violations += 1
                k_rec = 0
            residues.append(k_rec)
            moduli.append(q)
        # Recombine CRT.
        x_crt = 0
        m_crt = 1
        for res_i, mod_i in zip(residues, moduli):
            x_crt, m_crt = crt_pair(x_crt, m_crt, res_i, mod_i)
        step_totals.append(q_steps_total)
        if m_crt == product_q and x_crt == k:
            recoveries_ok += 1
        else:
            violations += 1
        if x_crt == k:
            secrets_ok += 1

    # Also verify CRT result reduced modulo r equals exact k for all trials.
    # (Since product_q > r and k in [0,r), x_crt must equal k, not just mod r.)

    mean_steps = sum(step_totals) / len(step_totals)
    max_steps = max(step_totals)
    min_steps = min(step_totals)
    sqrt_baseline = math.sqrt(math.pi * R_MAIN / 2.0)
    mean_speedup = sqrt_baseline / mean_steps if mean_steps > 0 else 0.0
    max_speedup = sqrt_baseline / max_steps if max_steps > 0 else 0.0
    steps_lt_5000 = (max_steps < 5000)
    speedup_gt_10 = (mean_speedup > 10.0 and max_speedup > 10.0)
    all_ok = (
        violations == 0
        and p_prime and r_prime and p_gt_2p31
        and main_nonsing and hasse_ok and main_pt_on_curve
        and rP_ok and rm1P_ok
        and all_invalid_ok and all_q_prime and all_q_le_5000
        and all_g_order_q and all_g_on_invalid and all_q_coprime
        and product_gt_r and curves_le_6
        and recoveries_ok == N_SECRETS
        and secrets_ok == N_SECRETS
        and steps_lt_5000 and speedup_gt_10
    )

    out = {
        "task": "T-8993",
        "seed": SEED,
        "p": P,
        "a": A,
        "b_main": B_MAIN,
        "r": R_MAIN,
        "p_prime_ok": p_prime,
        "r_prime_ok": r_prime,
        "p_gt_2pow31_ok": p_gt_2p31,
        "main_curve_nonsingular_ok": main_nonsing,
        "trace": trace,
        "hasse_unique_ok": hasse_ok,
        "main_generator_on_curve_ok": main_pt_on_curve,
        "main_unreduced_rP_O_ok": rP_ok,
        "main_unreduced_rm1P_neg_ok": rm1P_ok,
        "invalid_curves_count": len(INVALID),
        "invalid_curves_le_6_ok": curves_le_6,
        "product_q": product_q,
        "product_q_gt_r_ok": product_gt_r,
        "all_q_prime_ok": all_q_prime,
        "all_q_le_5000_ok": all_q_le_5000,
        "all_q_pairwise_coprime_ok": all_q_coprime,
        "all_generators_exact_order_q_ok": all_g_order_q,
        "all_generators_on_invalid_curve_ok": all_g_on_invalid,
        "secrets_tested": N_SECRETS,
        "exact_recoveries_ok": recoveries_ok,
        "crt_mod_product_exact_ok": secrets_ok,
        "all_secret_residues_match_ok": all(
            per_q_ok[q] == N_SECRETS for q in qs),
        "min_total_bsgs_steps": min_steps,
        "mean_total_bsgs_steps": round(mean_steps, 4),
        "max_total_bsgs_steps": max_steps,
        "max_baby_steps_info": max_baby_steps,
        "max_setup_steps_info": max_setup_steps,
        "max_giant_steps_info": max_giant_steps,
        "bsgs_steps_lt_5000_ok": steps_lt_5000,
        "sqrt_pi_r_over_2": round(sqrt_baseline, 4),
        "mean_speedup_vs_sqrt": round(mean_speedup, 4),
        "max_steps_speedup_vs_sqrt": round(max_speedup, 4),
        "speedup_gt_10x_ok": speedup_gt_10,
        "invalid_curve_oracle_model_only": True,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    for info in invalid_info:
        i = info["idx"]
        out.update({
            f"i{i}_bprime": info["bprime"],
            f"i{i}_q": info["q"],
            f"i{i}_gx": info["G"][0],
            f"i{i}_gy": info["G"][1],
            f"i{i}_q_prime": info["q_prime"],
            f"i{i}_q_le_5000": info["q_le_5000"],
            f"i{i}_bprime_nonsingular": info["bp_nonsing"],
            f"i{i}_bprime_differs": info["bp_diff"],
            f"i{i}_g_on_curve": info["G_on_curve"],
            f"i{i}_unreduced_qG_O": info["qG_ok"],
            f"i{i}_unreduced_qm1G_neg": info["qm1G_ok"],
            f"i{i}_ok": info["ok"],
            f"i{i}_residues_ok": per_q_ok[info["q"]],
        })

    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| invalid curve b' | q_i | G=(x,y) | order-q cert | residues/50 |",
        file=sys.stderr,
    )
    print("|---|---:|---|---|---:|", file=sys.stderr)
    for info in invalid_info:
        print(
            f"| {info['bprime']} | {info['q']} | "
            f"({info['G'][0]}, {info['G'][1]}) | "
            f"{info['qG_ok'] and info['qm1G_ok']} | "
            f"{per_q_ok[info['q']]}/{N_SECRETS} |",
            file=sys.stderr,
        )
    print(
        f"| p={P} | a={A} | b_main={B_MAIN} | r={R_MAIN} | "
        f"product_q={product_q} | sqrt(pi*r/2)={sqrt_baseline:.2f} |",
        file=sys.stderr,
    )
    print(
        f"| BSGS steps min/mean/max | {min_steps}/{mean_steps:.2f}/{max_steps} | "
        f"mean speedup | {mean_speedup:.2f}x | "
        f"max-step speedup | {max_speedup:.2f}x |", file=sys.stderr,
    )
    print(
        f"Completed T-8993 verification in {elapsed:.3f}s; "
        f"recoveries={recoveries_ok}/{N_SECRETS}, product_gt_r={product_gt_r}, "
        f"steps_max={max_steps}, mean_speedup={mean_speedup:.2f}x, "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
