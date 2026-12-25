#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8857:
Order-6 CM automorphism Pollard rho sqrt(6) speedup vs. fruitless cycles on
y^2 = x^3 + 3 over F_131203 (18-bit prime-order j=0 curve).

Curve:
  p = 131203 (prime, 18-bit, p = 1 mod 3)
  E : y^2 = x^3 + 3
  r = 131707 (prime, r = 1 mod 3, in [1e5, 4e5]); #E(F_p) = r
  G = (1, 131201) of exact order r.
CM automorphism phi(x,y) = (beta*x, y), beta = 64948 (beta^2+beta+1=0,
beta^3=1), acts on E[r] as scalar lambda = 78762 (lambda^2+lambda+1=0,
lambda^3=1 mod r), with phi(G) = [lambda]G.  The full order-6 orbit is
{+-P, +-phi(P), +-phi^2(P)}; canonical representative uses
min(x, beta*x, beta^2*x) mod p and y <= (p-1)/2.

Implements:
  (a) standard 16-partition R-adding Pollard rho (visited-table collision
      detection, exact k recovery);
  (b) order-6 equivalence-class rho with a stateless 1-step lookahead:
      from current canonical X, compute candidate Y=f(X) and perform one
      more canonical step Z=f(Y); if Y==X (self-loop) or Z==X (2-cycle),
      choose the deterministic alternate step (idx+1) mod 16 from X.
      This lookahead depends only on the current state (no previous-state
      variable and no visited-table db==0 escape).  If a committed step
      revisits a canonical point with equal coefficients (db==0), the
      trial is aborted and counted as a fruitless cycle (not escaped).

Runs 80 identical seeded ECDLP instances (same G,Q,r) for each arm,
verifying 100% exact Q=[k]P recovery on all non-aborted solves, and
reports standard/q6 mean steps, speedup, ratio to sqrt(pi*r/12), fruitless
abort rate, and escapes.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Constant-factor
automorphism speedup experiment only; no general security claim.
"""
import json
import math
import random
import sys
import time

P = 131203
B_COEF = 3
R = 131707
G = (1, 131201)
BETA = 64948
LAM = 78762
HALF_P = (P - 1) // 2
SEED = 8857
TRIALS = 80
N_PART = 16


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


def add(A, Bp, p=P):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def mul(k, A):
    if k < 0:
        A = None if A is None else (A[0], (-A[1]) % P)
        k = -k
    res = None
    q = A
    n = k
    while n:
        if n & 1:
            res = add(res, q)
        q = add(q, q)
        n >>= 1
    return res


def direct_point_count():
    exp = (P - 1) // 2
    cnt = 1
    for x in range(P):
        rhs = (x * x % P * x + B_COEF) % P
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, P) == 1:
            cnt += 2
    return cnt


def canon(Pt, a, b):
    """Canonical representative under order-6 group {+-1,+-lam,+-lam^2}."""
    if Pt is None:
        return None, a, b
    x0, y0 = Pt
    x1 = (BETA * x0) % P
    x2 = (BETA * x1) % P
    vals = (x0, x1, x2)
    m = min(range(3), key=lambda i: vals[i])
    x = vals[m]
    y = y0
    mult = pow(LAM, m, R)
    a = (a * mult) % R
    b = (b * mult) % R
    if y > HALF_P:
        y = P - y
        a = (-a) % R
        b = (-b) % R
    return (x, y), a, b


def solve_standard(Q, rng):
    sa = [rng.randrange(1, R) for _ in range(N_PART)]
    sb = [rng.randrange(1, R) for _ in range(N_PART)]
    sp = [add(mul(sa[j], G), mul(sb[j], Q)) for j in range(N_PART)]
    a = rng.randrange(1, R)
    b = rng.randrange(1, R)
    pt = add(mul(a, G), mul(b, Q))
    table = {pt: (a, b)}
    steps = 0
    while steps < 20000:
        steps += 1
        idx = 0 if pt is None else (pt[0] % N_PART)
        pt = add(pt, sp[idx])
        a = (a + sa[idx]) % R
        b = (b + sb[idx]) % R
        if pt in table:
            oa, ob = table[pt]
            db = (b - ob) % R
            if db != 0:
                k = ((oa - a) % R) * pow(db, -1, R) % R
                return k, steps, True
            return None, steps, False
        table[pt] = (a, b)
    return None, steps, False


def solve_q6(Q, rng):
    sa = [rng.randrange(1, R) for _ in range(N_PART)]
    sb = [rng.randrange(1, R) for _ in range(N_PART)]
    sp = [add(mul(sa[j], G), mul(sb[j], Q)) for j in range(N_PART)]

    def raw_step(pt, a, b, idx):
        npt = add(pt, sp[idx])
        na = (a + sa[idx]) % R
        nb = (b + sb[idx]) % R
        return canon(npt, na, nb)

    a = rng.randrange(1, R)
    b = rng.randrange(1, R)
    pt = add(mul(a, G), mul(b, Q))
    pt, a, b = canon(pt, a, b)
    table = {pt: (a, b)}
    steps = 0
    escapes = 0
    while steps < 20000:
        idx = 0 if pt is None else (pt[0] % N_PART)
        cand, ca, cb = raw_step(pt, a, b, idx)
        if cand == pt:
            # Stateless 1-cycle lookahead escape.
            alt = (idx + 1) % N_PART
            cand, ca, cb = raw_step(pt, a, b, alt)
            if cand != pt:
                escapes += 1
            else:
                return None, steps + 1, False, escapes, True
        else:
            # Stateless 1-step lookahead for a 2-cycle X -> Y -> X.
            idx2 = 0 if cand is None else (cand[0] % N_PART)
            cand2, _ca2, _cb2 = raw_step(cand, ca, cb, idx2)
            if cand2 == pt:
                alt = (idx + 1) % N_PART
                cand, ca, cb = raw_step(pt, a, b, alt)
                if cand != pt:
                    escapes += 1
                else:
                    return None, steps + 1, False, escapes, True
        steps += 1
        pt, a, b = cand, ca, cb
        if pt in table:
            oa, ob = table[pt]
            db = (b - ob) % R
            if db != 0:
                k = ((oa - a) % R) * pow(db, -1, R) % R
                return k, steps, True, escapes, False
            # Equal coefficients at a repeated canonical point: fruitless
            # cycle abort (never used as an escape oracle).
            return None, steps, False, escapes, True
        table[pt] = (a, b)
    return None, steps, False, escapes, True


def main():
    t0 = time.perf_counter()
    violations = 0

    # Curve and automorphism certification.
    p_ok = is_prime(P) and P % 3 == 1 and P.bit_length() == 18
    r_ok = is_prime(R) and 100000 <= R <= 400000 and R % 3 == 1
    b_ok = B_COEF % P != 0
    g_on = (G[1] * G[1] - (G[0] ** 3 + B_COEF)) % P == 0
    rG = mul(R, G)
    rm1G = mul(R - 1, G)
    g_order = (rG is None and rm1G == (G[0], (-G[1]) % P))
    cnt = direct_point_count()
    count_ok = (cnt == R)
    beta_ok = ((BETA * BETA + BETA + 1) % P == 0
               and pow(BETA, 3, P) == 1 and BETA != 1)
    lam_ok = ((LAM * LAM + LAM + 1) % R == 0
              and pow(LAM, 3, R) == 1 and LAM != 1)
    phiG = ((BETA * G[0]) % P, G[1])
    phi_eigen_ok = (mul(LAM, G) == phiG)
    if not (p_ok and r_ok and b_ok and g_on and g_order and count_ok
            and beta_ok and lam_ok and phi_eigen_ok):
        violations += 1

    # Verify canonical representative behavior on 10 seeded orbit checks.
    canon_ok = 0
    rng_c = random.Random(SEED * 77)
    for _ in range(10):
        a = rng_c.randrange(1, R)
        b = rng_c.randrange(1, R)
        Pt = add(mul(a, G), mul(b, G))  # Q=G arbitrary point check
        orbit = []
        cur = Pt
        for _m in range(3):
            orbit.append(cur)
            orbit.append(None if cur is None else (cur[0], (-cur[1]) % P))
            cur = None if cur is None else ((BETA * cur[0]) % P, cur[1])
        cans = [canon(O, a, b)[0] for O in orbit]
        if all(c == cans[0] for c in cans):
            canon_ok += 1
        else:
            violations += 1

    master = random.Random(SEED)
    secrets = [master.randrange(1, R) for _ in range(TRIALS)]
    Qs = [mul(k, G) for k in secrets]

    std_steps = []
    std_solved = 0
    std_verified = 0
    for i in range(TRIALS):
        k, st, ok = solve_standard(Qs[i], random.Random(SEED * 1000 + i))
        std_steps.append(st)
        if k is not None:
            std_solved += 1
            if ok and k == secrets[i] and mul(k, G) == Qs[i]:
                std_verified += 1
            else:
                violations += 1
        elif not ok:
            violations += 1

    q_steps_all = []
    q_steps_solved = []
    q_solved = 0
    q_verified = 0
    q_wrong = 0
    q_aborts = 0
    q_escapes_total = 0
    q_max_steps = 0
    for i in range(TRIALS):
        k, st, ok, esc, aborted = solve_q6(
            Qs[i], random.Random(SEED * 2000 + i)
        )
        q_steps_all.append(st)
        q_max_steps = max(q_max_steps, st)
        q_escapes_total += esc
        if aborted or k is None:
            q_aborts += 1
        else:
            q_solved += 1
            q_steps_solved.append(st)
            if ok and k == secrets[i] and mul(k, G) == Qs[i]:
                q_verified += 1
            else:
                q_wrong += 1
                violations += 1

    mean_std = sum(std_steps) / TRIALS
    mean_q_all = sum(q_steps_all) / TRIALS
    mean_q_solved = (sum(q_steps_solved) / len(q_steps_solved)
                     if q_steps_solved else 0.0)
    theo_std = math.sqrt(math.pi * R / 2.0)
    theo_q6 = math.sqrt(math.pi * R / 12.0)
    speedup = mean_std / mean_q_all
    ratio_q6 = mean_q_all / theo_q6
    speedup_solved = mean_std / mean_q_solved if mean_q_solved else 0.0
    ratio_q6_solved = (mean_q_solved / theo_q6 if mean_q_solved else 0.0)
    abort_rate = q_aborts / TRIALS
    speedup_ok = speedup >= 2.0
    ratio_ok = 0.90 <= ratio_q6 <= 1.25
    abort_ok = abort_rate < 0.10
    nonaborted_ok = (q_solved == q_verified and q_wrong == 0
                     and std_solved == std_verified == TRIALS)
    hypothesis_holds = speedup_ok and ratio_ok and abort_ok and nonaborted_ok
    if not hypothesis_holds:
        violations += 1

    print("| arm | solved/trials | mean steps | ratio to theory | fruitless aborts | escapes |",
          file=sys.stderr)
    print("|---|---:|---:|---:|---:|---:|", file=sys.stderr)
    print(
        f"| standard rho | {std_solved}/{TRIALS} | {mean_std:.4f} | "
        f"{mean_std / theo_std:.6f} (sqrt(pi r/2)) | 0 | 0 |",
        file=sys.stderr,
    )
    print(
        f"| order-6 rho (lookahead) | {q_solved}/{TRIALS} | {mean_q_all:.4f} | "
        f"{ratio_q6:.6f} (sqrt(pi r/12)) | {q_aborts}/{TRIALS} = "
        f"{abort_rate:.6f} | {q_escapes_total} |",
        file=sys.stderr,
    )
    print(
        f"speedup vs standard = {speedup:.4f} (>=2.0={speedup_ok}), "
        f"ratio to sqrt(pi*r/12) = {ratio_q6:.4f} in [0.90,1.25]={ratio_ok}, "
        f"abort rate = {abort_rate:.4f} <0.10={abort_ok}, "
        f"non-aborted verified = {q_verified}/{q_solved}",
        file=sys.stderr,
    )

    out = {
        "task": "T-8857",
        "seed": SEED,
        "p": P,
        "p_hex": hex(P),
        "b": B_COEF,
        "r": R,
        "r_hex": hex(R),
        "g_x": G[0],
        "g_y": G[1],
        "beta": BETA,
        "lambda": LAM,
        "p_prime_18bit_mod3_1_ok": p_ok,
        "r_prime_in_range_mod3_1_ok": r_ok,
        "b_nonzero_ok": b_ok,
        "basepoint_on_curve_ok": g_on,
        "basepoint_order_unreduced_ok": g_order,
        "direct_point_count": cnt,
        "direct_point_count_eq_r_ok": count_ok,
        "beta_order3_ok": beta_ok,
        "lambda_order3_ok": lam_ok,
        "phiG_eq_lambdaG_ok": phi_eigen_ok,
        "canonical_orbit_checks_ok": canon_ok,
        "trials": TRIALS,
        "standard_solved": std_solved,
        "standard_verified": std_verified,
        "standard_mean_steps": round(mean_std, 4),
        "standard_ratio_sqrt_pi_r_over_2": round(mean_std / theo_std, 6),
        "q6_solved": q_solved,
        "q6_verified": q_verified,
        "q6_wrong": q_wrong,
        "q6_fruitless_aborts": q_aborts,
        "q6_fruitless_abort_rate": round(abort_rate, 6),
        "q6_total_escapes": q_escapes_total,
        "q6_mean_escapes": round(q_escapes_total / TRIALS, 4),
        "q6_mean_steps_all_trials": round(mean_q_all, 4),
        "q6_ratio_sqrt_pi_r_over_12": round(ratio_q6, 6),
        "q6_mean_steps_solved_only": round(mean_q_solved, 4),
        "q6_ratio_solved_only": round(ratio_q6_solved, 6),
        "speedup_vs_standard": round(speedup, 6),
        "speedup_solved_only": round(speedup_solved, 6),
        "q6_max_steps": q_max_steps,
        "sqrt_pi_r_over_2": round(theo_std, 4),
        "sqrt_pi_r_over_12": round(theo_q6, 4),
        "speedup_ge_2p0_ok": speedup_ok,
        "ratio_in_0p90_1p25_ok": ratio_ok,
        "abort_rate_lt_0p10_ok": abort_ok,
        "all_nonaborted_recovered_ok": nonaborted_ok,
        "no_general_security_claim": True,
        "hypothesis_verdict": "verified" if hypothesis_holds else "falsified",
        "violations": violations,
        "ok": hypothesis_holds and violations == 0,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8857 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
