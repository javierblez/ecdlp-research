#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8851:
Multi-target Pollard rho sqrt(m) first-solve scaling across m in {1,4,16,64}
on the explicit 18-bit prime-order curve E/F_p : y^2 = x^3 + 3 over
p = 131203 with prime order r = 131707 and base point G = (1, 131201).

For each m in {1,4,16,64}, 60 seeded trials are run with m interleaved
target-specific walks over a shared 16-step additive partition (partition
index x % 16; shared coefficient pairs (s,t) used as step points
s*P + t*Q_i).  Each walk tracks states a*P + b*Q_i; the point at infinity
is included as the known state with representation (0,0), so hitting it or
a repeated state triggers the first collision check.  A trial succeeds
when the first collision yields the exact secret k_i (verified by
Q_i = k_i P).

The reported total steps is the number of interleaved walk-advance rounds
until the first non-trivial collision (equivalently the winning walk's
step count); this is the quantity compared with sqrt(pi*r/(2*m)).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite arithmetic
experiment only; no general ECDLP complexity or cryptographic security
claim.
"""
import json
import math
import random
import sys
import time

P_MOD = 131203
B_COEF = 3
R = 131707
G = (1, 131201)
SEED = 8851
TRIALS = 60
MS = (1, 4, 16, 64)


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


def add(A, Bp):
    if A is None:
        return Bp
    if Bp is None:
        return A
    x1, y1 = A
    x2, y2 = Bp
    if x1 == x2:
        if (y1 + y2) % P_MOD == 0:
            return None
        lam = (3 * x1 * x1) * pow((2 * y1) % P_MOD, -1, P_MOD) % P_MOD
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P_MOD, -1, P_MOD) % P_MOD
    x3 = (lam * lam - x1 - x2) % P_MOD
    y3 = (lam * (x1 - x3) - y1) % P_MOD
    return (x3, y3)


def mul(k, P):
    if k < 0:
        P = (P[0], (-P[1]) % P_MOD)
        k = -k
    res = None
    q = P
    while k:
        if k & 1:
            res = add(res, q)
        q = add(q, q)
        k >>= 1
    return res


def direct_point_count():
    exp = (P_MOD - 1) // 2
    cnt = 1
    for x in range(P_MOD):
        rhs = (x * x % P_MOD * x + B_COEF) % P_MOD
        if rhs == 0:
            cnt += 1
        elif pow(rhs, exp, P_MOD) == 1:
            cnt += 2
    return cnt


def run_trial(m, secrets, step_coeffs):
    """Run m interleaved target-specific walks until first collision."""
    P = G
    targets = [mul(k, P) for k in secrets]
    tables = []
    for Q in targets:
        tbl = []
        for s, t in step_coeffs:
            pt = add(mul(s, P), mul(t, Q))
            tbl.append((pt, s, t))
        tables.append(tbl)
    visited = []
    cur = []
    coeff = []
    for i in range(m):
        # None is the known identity state 0*P + 0*Q_i.
        visited.append({None: (0, 0), targets[i]: (0, 1)})
        cur.append(targets[i])
        coeff.append((0, 1))
    rounds = 0
    while True:
        rounds += 1
        for i in range(m):
            if cur[i] is None:
                j = 0
            else:
                j = cur[i][0] % 16
            pt, s, t = tables[i][j]
            nxt = add(cur[i], pt)
            na = (coeff[i][0] + s) % R
            nb = (coeff[i][1] + t) % R
            infinity_hit = nxt is None
            if nxt in visited[i]:
                ao, bo = visited[i][nxt]
                db = (nb - bo) % R
                if db != 0:
                    k = ((ao - na) % R) * pow(db, -1, R) % R
                    ok = (mul(k, P) == targets[i] and k == secrets[i])
                    return {
                        "ok": ok,
                        "rounds": rounds,
                        "walk": i,
                        "infinity": infinity_hit,
                        "degenerate": False,
                    }
                return {
                    "ok": False,
                    "rounds": rounds,
                    "walk": i,
                    "infinity": infinity_hit,
                    "degenerate": True,
                }
            visited[i][nxt] = (na, nb)
            cur[i] = nxt
            coeff[i] = (na, nb)
        if rounds > 20000:
            return {"ok": False, "rounds": rounds, "walk": -1,
                    "infinity": False, "degenerate": False}


def main():
    t0 = time.perf_counter()
    violations = 0

    p_prime = is_prime(P_MOD)
    r_prime = is_prime(R)
    smooth = (4 * 0 + 27 * B_COEF * B_COEF) % P_MOD != 0
    root = math.isqrt(P_MOD)
    hasse_lo = P_MOD + 1 - 2 * (root + 1)
    hasse_hi = P_MOD + 1 + 2 * (root + 1)
    hasse_ok = (hasse_lo <= R <= hasse_hi and 2 * R > hasse_hi)
    g_on = (G[1] * G[1] - (G[0] ** 3 + B_COEF)) % P_MOD == 0
    rG = mul(R, G)
    rm1G = mul(R - 1, G)
    g_order_ok = (rG is None and rm1G == (G[0], (-G[1]) % P_MOD))
    counted = direct_point_count()
    count_ok = counted == R
    if not (p_prime and r_prime and smooth and hasse_ok and g_on
            and g_order_ok and count_ok):
        violations += 1

    rng = random.Random(SEED)
    step_coeffs = []
    seen = set()
    while len(step_coeffs) < 16:
        s = rng.randrange(1, R)
        t = rng.randrange(1, R)
        key = s * R + t
        if key in seen:
            continue
        seen.add(key)
        step_coeffs.append((s, t))

    out = {
        "task": "T-8851",
        "seed": SEED,
        "p": P_MOD,
        "p_hex": hex(P_MOD),
        "b": B_COEF,
        "r": R,
        "r_hex": hex(R),
        "p_prime_ok": p_prime,
        "r_prime_ok": r_prime,
        "smooth_ok": smooth,
        "hasse_unique_order_ok": hasse_ok,
        "basepoint_on_curve_ok": g_on,
        "basepoint_order_unreduced_ok": g_order_ok,
        "direct_point_count": counted,
        "direct_point_count_eq_r_ok": count_ok,
        "step_count": 16,
        "trials_per_m": TRIALS,
        "total_infinity_collisions": 0,
        "total_degenerate_collisions": 0,
        "no_ecdlp_security_claim": True,
    }
    print("| m | success | mean steps | sqrt(pi*r/(2m)) | ratio | in band |",
          file=sys.stderr)
    print("|---:|---:|---:|---:|---:|---|", file=sys.stderr)

    all_ok = True
    for m in MS:
        successes = 0
        steps_list = []
        inf_hits = 0
        deg_hits = 0
        for _ in range(TRIALS):
            secrets = [rng.randrange(1, R) for _ in range(m)]
            res = run_trial(m, secrets, step_coeffs)
            if res["ok"]:
                successes += 1
            steps_list.append(res["rounds"])
            if res["infinity"]:
                inf_hits += 1
            if res["degenerate"]:
                deg_hits += 1
        mean_steps = sum(steps_list) / TRIALS
        theo = math.sqrt(math.pi * R / (2.0 * m))
        ratio = mean_steps / theo
        in_band = 0.85 <= ratio <= 1.15
        all_solved = successes == TRIALS
        if not (all_solved and in_band and deg_hits == 0):
            violations += 1
            all_ok = False
        out.update({
            f"m{m}_trials": TRIALS,
            f"m{m}_successes": successes,
            f"m{m}_all_recovered_ok": all_solved,
            f"m{m}_mean_steps": round(mean_steps, 4),
            f"m{m}_theoretical": round(theo, 4),
            f"m{m}_ratio": round(ratio, 6),
            f"m{m}_within_0p85_1p15_ok": in_band,
            f"m{m}_infinity_collisions": inf_hits,
            f"m{m}_degenerate_collisions": deg_hits,
        })
        out["total_infinity_collisions"] += inf_hits
        out["total_degenerate_collisions"] += deg_hits
        print(
            f"| {m} | {successes}/{TRIALS} | {mean_steps:.4f} | "
            f"{theo:.4f} | {ratio:.6f} | {in_band} |",
            file=sys.stderr,
        )

    total_expected = TRIALS * len(MS)
    total_success = sum(out[f"m{m}_successes"] for m in MS)
    out.update({
        "total_expected_trials": total_expected,
        "total_successes": total_success,
        "total_degenerate_collisions": out["total_degenerate_collisions"],
        "all_m_bands_ok": all_ok,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "violations": violations,
        "ok": all_ok and violations == 0 and total_success == total_expected,
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8851 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
