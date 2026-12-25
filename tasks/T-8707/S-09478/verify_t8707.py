#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8707:
Pollard's rho fruitless-cycle rate under negation-map walks on the inline
prime-order curve E/F_262147: y^2 = x^3 + x + 6, order N=262111 (prime),
generator G=(2,4).

Four configurations over 100 deterministic seeded ECDLP instances each:
  (a) full-group r=16 Teske adding-walk rho;
  (b) negation-map r=8 without escape;
  (c) negation-map r=16 with deterministic 2-step-lookahead doubling escape
      (including a doubling escape on repeat collisions);
  (d) negation-map r=32 without escape.

For speed, the exact group table c -> c*G (x-coordinate and canonical sign
y <= (p-1)/2) is built once by 262,111 affine EC additions; scalar walk
steps use exact group addition in this table and canonicalize by negation.
Every recovered scalar is independently verified by unreduced EC scalar
multiplication [k_rec]G == Q.  Reports fruitless failure rates (failed walk
attempts / total resolved attempts), fruitless events per step, mean total
steps to a valid verified collision (including restart/escape overhead),
and speedup versus full-group rho and sqrt(2).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite statistical
benchmark only; no ECDLP complexity or cryptographic security claim.
"""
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
HALF = (P - 1) // 2
SEED = 8707
TRIALS = 100
SQRT_N = math.isqrt(N)
MAX_ATTEMPT_STEPS = 10 * SQRT_N + 500
MAX_TOTAL_STEPS = 2_000_000
MAX_ATTEMPTS = 20000

CONFIGS = (
    ("full16", "full", 16, 0),
    ("neg8", "neg", 8, 1),
    ("escape16", "escape", 16, 2),
    ("neg32", "neg", 32, 3),
)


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


def ec_neg(pt):
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P) % P
    else:
        lam = (y2 - y1) * pow((x2 - x1) % P, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k, pt):
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(pt))
    R = None
    Q = pt
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q)
        Q = ec_add(Q, Q)
        n >>= 1
    return R


def build_group_table():
    """Return xs[c] = x(c*G) and signs[c] = +1 if y(c*G)<=half else -1."""
    xs = [0] * N
    signs = [1] * N
    cur = None
    for c in range(N):
        if cur is not None:
            xs[c] = cur[0]
            signs[c] = 1 if cur[1] <= HALF else -1
        cur = ec_add(cur, G)
    if cur is not None:
        raise RuntimeError("G does not have order N")
    return xs, signs


def canonicalize(c, aa, bb, signs):
    if c != 0 and signs[c] < 0:
        return (-c) % N, (-aa) % N, (-bb) % N
    return c, aa, bb


def run_trial(k_true, mode, r, seed, xs, signs, Q):
    full = (mode == "full")
    rng = random.Random(seed)
    total_steps = 0
    attempts = 0
    valid_attempts = 0
    fruitless_failures = 0
    timeout_failures = 0
    invalid_recoveries = 0
    escapes_2cycle = 0
    escapes_repeat = 0
    solved = False
    verified = False

    while attempts < MAX_ATTEMPTS and total_steps < MAX_TOTAL_STEPS and not solved:
        attempts += 1
        s = [rng.randrange(1, N) for _ in range(r)]
        t = [rng.randrange(1, N) for _ in range(r)]
        step_scalar = [(s[j] + t[j] * k_true) % N for j in range(r)]
        a0 = rng.randrange(1, N)
        b0 = rng.randrange(1, N)
        c = (a0 + b0 * k_true) % N
        aa, bb = a0, b0
        if not full:
            c, aa, bb = canonicalize(c, aa, bb, signs)
        table = {c: (aa, bb)}
        prev_c = None
        attempt_steps = 0
        failed = False
        while attempt_steps < MAX_ATTEMPT_STEPS and total_steps < MAX_TOTAL_STEPS:
            idx = 0 if c == 0 else xs[c] % r
            nxt = (c + step_scalar[idx]) % N
            na = (aa + s[idx]) % N
            nb = (bb + t[idx]) % N
            if not full:
                nxt, na, nb = canonicalize(nxt, na, nb, signs)
            if mode == "escape":
                if prev_c is not None and nxt == prev_c:
                    # 2-step lookahead: doubling-escape current canonical point
                    nxt = (2 * c) % N
                    na = (2 * aa) % N
                    nb = (2 * bb) % N
                    nxt, na, nb = canonicalize(nxt, na, nb, signs)
                    escapes_2cycle += 1
                elif nxt in table and (nb - table[nxt][1]) % N == 0:
                    # repeat collision with zero relation -> doubling escape
                    nxt = (2 * c) % N
                    na = (2 * aa) % N
                    nb = (2 * bb) % N
                    nxt, na, nb = canonicalize(nxt, na, nb, signs)
                    escapes_repeat += 1
            total_steps += 1
            attempt_steps += 1
            if nxt in table:
                oa, ob = table[nxt]
                da = (na - oa) % N
                db = (nb - ob) % N
                if db == 0:
                    fruitless_failures += 1
                    failed = True
                    break
                k_rec = (-da * pow(db, -1, N)) % N
                if k_rec == k_true and ec_mul_unreduced(k_rec, G) == Q:
                    solved = True
                    verified = True
                    valid_attempts += 1
                else:
                    invalid_recoveries += 1
                    failed = True
                break
            table[nxt] = (na, nb)
            if not full:
                prev_c = c
            c, aa, bb = nxt, na, nb
        if not solved and not failed:
            timeout_failures += 1
    return {
        "solved": solved,
        "verified": verified,
        "total_steps": total_steps,
        "attempts": attempts,
        "valid_attempts": valid_attempts,
        "fruitless_failures": fruitless_failures,
        "timeout_failures": timeout_failures,
        "invalid_recoveries": invalid_recoveries,
        "escapes_2cycle": escapes_2cycle,
        "escapes_repeat": escapes_repeat,
    }


def main():
    t0 = time.perf_counter()
    violations = 0
    p_prime = is_prime(P)
    n_prime = is_prime(N)
    g_on = on_curve(G)
    g_order = (
        ec_mul_unreduced(N, G) is None
        and ec_mul_unreduced(N - 1, G) == ec_neg(G)
    )
    if not (p_prime and n_prime and g_on and g_order):
        violations += 1
    xs, signs = build_group_table()

    master = random.Random(SEED)
    targets = [master.randrange(1, N) for _ in range(TRIALS)]
    by_config = {}
    total_solved = 0
    total_verified = 0
    total_fruitless_events = 0
    out = {
        "task": "T-8707",
        "p": P,
        "a": A,
        "b": B,
        "N": N,
        "N_bits": N.bit_length(),
        "generator_x": G[0],
        "generator_y": G[1],
        "seed": SEED,
        "trials_per_config": TRIALS,
        "sqrt2_rounded": round(math.sqrt(2.0), 6),
        "no_ecdlp_security_claim": True,
    }

    for name, mode, r, cid in CONFIGS:
        solved = 0
        verified = 0
        steps_total = 0
        attempts_total = 0
        valid_attempts = 0
        fruitless_fail = 0
        timeout_fail = 0
        invalid_rec = 0
        esc2 = 0
        escR = 0
        for i, k in enumerate(targets):
            Q = ec_mul_unreduced(k, G)
            res = run_trial(k, mode, r, 8707000 + cid * 100000 + i * 97,
                            xs, signs, Q)
            solved += int(res["solved"])
            verified += int(res["verified"])
            steps_total += res["total_steps"]
            attempts_total += res["attempts"]
            valid_attempts += res["valid_attempts"]
            fruitless_fail += res["fruitless_failures"]
            timeout_fail += res["timeout_failures"]
            invalid_rec += res["invalid_recoveries"]
            esc2 += res["escapes_2cycle"]
            escR += res["escapes_repeat"]
        violations += invalid_rec
        if verified != solved:
            violations += 1
        total_solved += solved
        total_verified += verified
        total_fruitless_events += fruitless_fail + esc2 + escR
        mean_steps = (steps_total / solved) if solved else 0.0
        fail_rate = (
            100.0 * fruitless_fail / (fruitless_fail + valid_attempts)
            if (fruitless_fail + valid_attempts) else 0.0
        )
        event_rate = (
            100.0 * (fruitless_fail + esc2 + escR) / steps_total
            if steps_total else 0.0
        )
        by_config[name] = {
            "mean_steps": mean_steps,
            "fail_rate": fail_rate,
            "event_rate": event_rate,
        }
        out.update({
            f"{name}_r": r,
            f"{name}_trials": TRIALS,
            f"{name}_solved": solved,
            f"{name}_verified": verified,
            f"{name}_total_steps": steps_total,
            f"{name}_mean_steps_to_valid_collision": round(mean_steps, 4),
            f"{name}_attempts": attempts_total,
            f"{name}_valid_collision_attempts": valid_attempts,
            f"{name}_fruitless_failure_attempts": fruitless_fail,
            f"{name}_timeout_attempts": timeout_fail,
            f"{name}_fruitless_failure_rate_pct": round(fail_rate, 4),
            f"{name}_escape_2cycle_events": esc2,
            f"{name}_escape_repeat_events": escR,
            f"{name}_fruitless_event_rate_per_step_pct": round(event_rate, 4),
            f"{name}_invalid_recoveries": invalid_rec,
        })

    full_mean = by_config["full16"]["mean_steps"]
    for name in ("full16", "neg8", "escape16", "neg32"):
        sp = (full_mean / by_config[name]["mean_steps"]
              if by_config[name]["mean_steps"] else 0.0)
        ratio = sp / math.sqrt(2.0)
        out[f"{name}_speedup_vs_full"] = round(sp, 6)
        out[f"{name}_speedup_over_sqrt2"] = round(ratio, 6)

    escape_fail = by_config["escape16"]["fail_rate"]
    neg8_fail = by_config["neg8"]["fail_rate"]
    neg32_fail = by_config["neg32"]["fail_rate"]
    escape_ratio = out["escape16_speedup_over_sqrt2"]
    out.update({
        "neg8_fruitless_failure_rate_gt_2pct": neg8_fail > 2.0,
        "escape16_fruitless_failure_rate_lt_0p5pct": escape_fail < 0.5,
        "neg32_fruitless_failure_rate_lt_0p5pct": neg32_fail < 0.5,
        "escape16_speedup_within_2pct_of_sqrt2": abs(escape_ratio - 1.0) <= 0.02,
        "total_trials": len(CONFIGS) * TRIALS,
        "total_solved": total_solved,
        "total_verified": total_verified,
        "total_fruitless_events": total_fruitless_events,
        "violations": violations,
        "ok": (
            violations == 0
            and p_prime and n_prime and g_on and g_order
            and total_solved == len(CONFIGS) * TRIALS
            and total_verified == total_solved
        ),
    })
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(f"Completed T-8707 verification in {elapsed:.3f}s", file=sys.stderr)
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    if not out["ok"]:
        sys.exit(1)


if __name__ == "__main__":
    main()
