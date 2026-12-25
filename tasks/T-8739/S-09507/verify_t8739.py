#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8739:
Pollard's rho with r=32 adding walk and three partition functions on a
prime-order curve E/F_262147: y^2 = x^3 + x + 6, order N=262111 (prime),
generator G=(2,4).

For each of 80 deterministic seeded trials, use the exact same target
Q=[k_true]G, the exact same 32-step adding table R_j=[s_j]G+[t_j]Q, and
the exact same deterministic starting point list, comparing:
  (a) low5:      x(P) mod 32
  (b) paritymix: (x(P) xor (x(P) >> 5)) mod 32
  (c) sha256:    int(SHA256(x(P) as 3 big-endian bytes)) mod 32

Each walk stores visited affine points with coefficients (a,b) such that
P=[a]G+[b]Q; on a collision it solves k=(a_old-a_new)/(b_new-b_old) mod N
and verifies unreduced [k]G == Q.  Standard restart with a fresh starting
point is used only if a collision has zero denominator or yields an
invalid recovery; all such attempts and their steps are included in the
mean step count.  No visited-table escape oracle or stateful lookahead is
used.

Reports for each partition: solved/verified trials, mean steps and ratio
to sqrt(pi*N/2), fruitless restarts, step-index frequencies and a
chi-squared uniformity statistic/p-value (df=31).  Emits flat timing-free
scalar ECDLP_RESULT_JSON.  Finite statistical experiment only; no ECDLP
complexity or cryptographic security claim.
"""
import hashlib
import json
import math
import random
import sys
import time

P = 262147
A = 1
B = 6
N = 262111
G = (2, 4)
SEED = 8739
TRIALS = 80
R_STEPS = 32
MAX_ATTEMPT_STEPS = 20 * math.isqrt(N) + 1000
MAX_ATTEMPTS = 64
START_POOL = 16

FUNCS = ("low5", "paritymix", "sha256")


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


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def aff_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def aff_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def scalar_mul_unreduced(k, pt):
    if k < 0:
        pt = aff_neg(pt)
        k = -k
    if k == 0 or pt is None:
        return None
    R = None
    Q = pt
    n = k
    while n > 0:
        if n & 1:
            R = aff_add(R, Q)
        Q = aff_add(Q, Q)
        n >>= 1
    return R


def point_count(p):
    total = p + 1
    exp = (p - 1) // 2
    for x in range(p):
        rhs = (x * x % p * x + A * x + B) % p
        if rhs == 0:
            continue
        if pow(rhs, exp, p) == 1:
            total += 1
        else:
            total -= 1
    return total


def partition(func, pt):
    x = pt[0]
    if func == "low5":
        return x % R_STEPS
    if func == "paritymix":
        return (x ^ (x >> 5)) % R_STEPS
    data = x.to_bytes(3, "big")
    digest = hashlib.sha256(data).digest()
    return int.from_bytes(digest, "big") % R_STEPS


def gammq(a, x):
    """Regularized upper incomplete gamma Q(a,x), pure stdlib."""
    if x <= 0.0:
        return 1.0
    if x < a + 1.0:
        ap = a
        summ = 1.0 / a
        delt = summ
        for _ in range(2000):
            ap += 1.0
            delt *= x / ap
            summ += delt
            if abs(delt) < abs(summ) * 1e-14:
                break
        p_val = summ * math.exp(-x + a * math.log(x) - math.lgamma(a))
        return max(0.0, min(1.0, 1.0 - p_val))
    b = x + 1.0 - a
    c = 1e300
    d = 1.0 / b
    h = d
    for i in range(1, 2000):
        an = -i * (i - a)
        b += 2.0
        d = an * d + b
        if abs(d) < 1e-300:
            d = 1e-300
        c = b + an / c
        if abs(c) < 1e-300:
            c = 1e-300
        d = 1.0 / d
        delta = d * c
        h *= delta
        if abs(delta - 1.0) < 1e-14:
            break
    return max(0.0, min(1.0, math.exp(-x + a * math.log(x) - math.lgamma(a)) * h))


def make_setup(k_true, Q, rng):
    s_vals = []
    t_vals = []
    step_points = []
    while len(step_points) < R_STEPS:
        s = rng.randrange(1, N)
        t = rng.randrange(1, N)
        pt = aff_add(scalar_mul_unreduced(s, G),
                     scalar_mul_unreduced(t, Q))
        if pt is not None and on_curve(pt):
            s_vals.append(s)
            t_vals.append(t)
            step_points.append(pt)
    starts = []
    while len(starts) < START_POOL:
        a0 = rng.randrange(1, N)
        b0 = rng.randrange(1, N)
        p0 = aff_add(scalar_mul_unreduced(a0, G),
                     scalar_mul_unreduced(b0, Q))
        if p0 is not None and on_curve(p0):
            starts.append((a0, b0, p0))
    return s_vals, t_vals, step_points, starts


def run_partition(func, k_true, Q, setup):
    s_vals, t_vals, step_points, starts = setup
    total_steps = 0
    fruitless_restarts = 0
    infinity_restarts = 0
    timeout_restarts = 0
    solved = False
    verified = False
    k_rec_final = None
    step_freq = [0] * R_STEPS

    for attempt in range(MAX_ATTEMPTS):
        a0, b0, P0 = starts[attempt % len(starts)]
        a, b = a0, b0
        Pcur = P0
        visited = {Pcur: (a, b)}
        attempt_steps = 0
        collision = None
        hit_infinity = False
        while attempt_steps < MAX_ATTEMPT_STEPS:
            idx = partition(func, Pcur)
            step_freq[idx] += 1
            Pnext = aff_add(Pcur, step_points[idx])
            a_next = (a + s_vals[idx]) % N
            b_next = (b + t_vals[idx]) % N
            total_steps += 1
            attempt_steps += 1
            if Pnext is None:
                hit_infinity = True
                break
            if Pnext in visited:
                collision = (Pnext, visited[Pnext], (a_next, b_next))
                break
            visited[Pnext] = (a_next, b_next)
            Pcur, a, b = Pnext, a_next, b_next
        if collision is None:
            if hit_infinity:
                infinity_restarts += 1
            else:
                timeout_restarts += 1
            continue
        _, (a_old, b_old), (a_new, b_new) = collision
        db = (b_new - b_old) % N
        if db == 0:
            fruitless_restarts += 1
            continue
        da = (a_old - a_new) % N
        k_rec = da * pow(db, -1, N) % N
        if scalar_mul_unreduced(k_rec, G) == Q:
            solved = True
            verified = k_rec == k_true
            k_rec_final = k_rec
            break
        fruitless_restarts += 1

    return {
        "solved": solved,
        "verified": verified,
        "k_rec": k_rec_final,
        "total_steps": total_steps,
        "fruitless_restarts": fruitless_restarts,
        "infinity_restarts": infinity_restarts,
        "timeout_restarts": timeout_restarts,
        "step_freq": step_freq,
    }


def main():
    t0 = time.perf_counter()
    violations = 0
    p_prime = is_prime(P)
    n_prime = is_prime(N)
    g_on = on_curve(G)
    nG = scalar_mul_unreduced(N, G)
    nm1G = scalar_mul_unreduced(N - 1, G)
    order_ok = nG is None
    nm1_ok = nm1G == aff_neg(G)
    exact_count = point_count(P)
    count_ok = exact_count == N
    if not (p_prime and n_prime and g_on and order_ok and nm1_ok and count_ok):
        violations += 1

    sqrt_target = math.sqrt(math.pi * N / 2.0)
    master = random.Random(SEED)
    # Pre-generate common trial targets so every partition sees identical trials.
    trial_targets = []
    for i in range(TRIALS):
        trng = random.Random(SEED * 1000 + i)
        k_true = trng.randrange(1, N)
        Q = scalar_mul_unreduced(k_true, G)
        setup_rng = random.Random(SEED * 10000 + i)
        setup = make_setup(k_true, Q, setup_rng)
        trial_targets.append((k_true, Q, setup))

    stats = {
        func: {
            "solved": 0,
            "verified": 0,
            "invalid_recoveries": 0,
            "total_steps": 0,
            "fruitless_restarts": 0,
            "infinity_restarts": 0,
            "timeout_restarts": 0,
            "step_freq": [0] * R_STEPS,
            "step_counts_list": [],
        }
        for func in FUNCS
    }

    for k_true, Q, setup in trial_targets:
        for func in FUNCS:
            res = run_partition(func, k_true, Q, setup)
            st = stats[func]
            if res["solved"]:
                st["solved"] += 1
            if res["verified"]:
                st["verified"] += 1
            elif res["solved"]:
                st["invalid_recoveries"] += 1
                violations += 1
            else:
                violations += 1
            st["total_steps"] += res["total_steps"]
            st["fruitless_restarts"] += res["fruitless_restarts"]
            st["infinity_restarts"] += res["infinity_restarts"]
            st["timeout_restarts"] += res["timeout_restarts"]
            st["step_counts_list"].append(res["total_steps"])
            for j in range(R_STEPS):
                st["step_freq"][j] += res["step_freq"][j]

    out = {
        "task": "T-8739",
        "curve": "y^2=x^3+x+6 over F_262147",
        "p": P,
        "a": A,
        "b": B,
        "N": N,
        "N_bits": N.bit_length(),
        "generator_x": G[0],
        "generator_y": G[1],
        "seed": SEED,
        "trials_per_partition": TRIALS,
        "r_steps": R_STEPS,
        "p_prime_ok": p_prime,
        "N_prime_ok": n_prime,
        "g_on_curve_ok": g_on,
        "unreduced_NG_is_O_ok": order_ok,
        "unreduced_Nm1G_is_negG_ok": nm1_ok,
        "exact_point_count": exact_count,
        "exact_point_count_eq_N_ok": count_ok,
        "sqrt_pi_N_over_2": round(sqrt_target, 4),
        "no_ecdlp_security_claim": True,
    }

    means = {}
    for func in FUNCS:
        st = stats[func]
        mean_steps = st["total_steps"] / TRIALS if TRIALS else 0.0
        ratio = mean_steps / sqrt_target
        means[func] = mean_steps
        # Test step-index uniformity over 32 bins (df = 31).
        total_idx = sum(st["step_freq"])
        expected = total_idx / R_STEPS if R_STEPS else 0.0
        chi2 = (
            sum((c - expected) ** 2 for c in st["step_freq"]) / expected
            if expected > 0 else 0.0
        )
        p_value = gammq((R_STEPS - 1) / 2.0, chi2 / 2.0)
        min_freq = min(st["step_freq"])
        max_freq = max(st["step_freq"])
        out.update({
            f"{func}_solved": st["solved"],
            f"{func}_verified": st["verified"],
            f"{func}_invalid_recoveries": st["invalid_recoveries"],
            f"{func}_total_steps": st["total_steps"],
            f"{func}_mean_steps_to_collision": round(mean_steps, 4),
            f"{func}_mean_over_sqrt_pi_N_over_2": round(ratio, 6),
            f"{func}_within_8pct_of_sqrt_pi_N_over_2": abs(ratio - 1.0) <= 0.08,
            f"{func}_fruitless_restarts": st["fruitless_restarts"],
            f"{func}_infinity_restarts": st["infinity_restarts"],
            f"{func}_timeout_restarts": st["timeout_restarts"],
            f"{func}_step_index_total": total_idx,
            f"{func}_step_index_min_freq": min_freq,
            f"{func}_step_index_max_freq": max_freq,
            f"{func}_chi2_31dof": round(chi2, 4),
            f"{func}_chi2_p_value": round(p_value, 6),
        })

    low_mean = means["low5"]
    sha_mean = means["sha256"]
    rel_diff = abs(low_mean - sha_mean) / sha_mean if sha_mean else 0.0
    within_5pct = rel_diff <= 0.05
    low_within_8 = abs(low_mean / sqrt_target - 1.0) <= 0.08
    sha_within_8 = abs(sha_mean / sqrt_target - 1.0) <= 0.08
    out.update({
        "low5_vs_sha256_relative_mean_diff": round(rel_diff, 6),
        "low5_vs_sha256_within_5pct": within_5pct,
        "low5_and_sha256_both_within_8pct_target": low_within_8 and sha_within_8,
        "hypothesis_supported": within_5pct and low_within_8 and sha_within_8,
        "violations": violations,
        "ok": (
            violations == 0
            and p_prime and n_prime and g_on and order_ok and nm1_ok
            and count_ok
            and all(
                stats[f]["solved"] == TRIALS
                and stats[f]["verified"] == TRIALS
                for f in FUNCS
            )
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8739 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
