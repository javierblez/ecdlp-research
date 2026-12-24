#!/usr/bin/env python3
"""T-7698: synthetic Cheon d-factor MITM vs BSGS and auxiliary control.

Pure-stdlib, deterministic.  All numerical results in ECDLP_RESULT_JSON are
operation counts/booleans/floats derived without wall-clock timing; human
readable per-trial rows and timings are printed on non-JSON lines.
"""

import json
import math
import time

OPS = 0


def is_prime_deterministic(n):
    """Deterministic Miller-Rabin with fixed witness list for n < 2^64."""
    if n < 2:
        return False
    small = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]
    for q in small:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


class RNG:
    def __init__(self, seed):
        self.state = seed & ((1 << 64) - 1)

    def next(self):
        self.state = (self.state * 6364136223846793005 + 1442695040888963407) & ((1 << 64) - 1)
        return self.state

    def randrange(self, n):
        return self.next() % n


def mod_sqrt(n, p):
    """Tonelli-Shanks square root modulo odd prime p; None if nonsquare."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = (r * b) % p
        t = (t * b * b) % p
        c = (b * b) % p
        m = i
    return r


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p, a):
    """Affine short-Weierstrass point addition from scratch; counts additions."""
    global OPS
    if P is None:
        return Q
    if Q is None:
        return P
    OPS += 1
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    if k < 0:
        return ec_mul(-k, ec_neg(P, p), p, a)
    R = None
    base = P
    while k > 0:
        if k & 1:
            R = ec_add(R, base, p, a)
        k >>= 1
        if k:
            base = ec_add(base, base, p, a)
    return R


def is_on_curve(P, p, a, b):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def iroot3(n):
    lo, hi = 0, 1
    while hi ** 3 <= n:
        hi *= 2
    while lo + 1 < hi:
        mid = (lo + hi) // 2
        if mid ** 3 <= n:
            lo = mid
        else:
            hi = mid
    return lo


def cheon_mitm(d, P, Q, p, a, r):
    """Baby x*A (x<m) / giant P - y*(m*A) (y<=m), A = d^-1 P, m=isqrt(d)+1."""
    global OPS
    inv_d = pow(d, -1, r)
    A = ec_mul(inv_d, P, p, a)
    m = math.isqrt(d) + 1
    OPS = 0
    baby = {}
    cur = None
    for x in range(m):
        baby[cur] = x
        if x + 1 < m:
            cur = ec_add(cur, A, p, a)
    mA = ec_mul(m, A, p, a)
    neg_mA = ec_neg(mA, p)
    cur = P
    found = None
    y_hit = 0
    spurious = 0
    for y in range(m + 1):
        if cur in baby:
            x = baby[cur]
            d_rec = (x + y * m) % r
            # Verify candidates without charging the verification work to the
            # MITM search operation count.
            before = OPS
            valid = (ec_mul(d_rec, P, p, a) == Q and ec_mul(d_rec, A, p, a) == P)
            OPS = before
            if valid:
                found = d_rec
                y_hit = y
                break
            spurious += 1
        cur = ec_add(cur, neg_mA, p, a)
    ops = OPS
    return found, A, ops, m, spurious, y_hit


def bsgs(P, Q, p, a, r):
    """Textbook baby-step giant-step on prime-order subgroup; counts additions."""
    global OPS
    m = math.isqrt(r) + 1
    OPS = 0
    baby = {}
    cur = None
    for x in range(m):
        baby[cur] = x
        if x + 1 < m:
            cur = ec_add(cur, P, p, a)
    mP = ec_mul(m, P, p, a)
    neg_mP = ec_neg(mP, p)
    cur = Q
    found = None
    giant_steps = 0
    for j in range(m + 1):
        if cur in baby:
            found = (baby[cur] + j * m) % r
            giant_steps = j
            break
        cur = ec_add(cur, neg_mP, p, a)
    ops = OPS
    return found, ops, m, giant_steps


def sample_random_point(p, a, b, rng):
    while True:
        x = rng.randrange(p)
        rhs = (x * x * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None:
            P = (x, y)
            if is_on_curve(P, p, a, b):
                return P


def main():
    start = time.perf_counter()
    global OPS
    curves = [
        {
            "id": 1,
            "p": 1073741689,
            "r": 1073678797,
            "a": 0,
            "b": 17,
            "G": (1, 38755192),
            "seed": 0x2026122401,
        },
        {
            "id": 2,
            "p": 1073741671,
            "r": 1073683981,
            "a": 0,
            "b": 6,
            "G": (5, 301727783),
            "seed": 0x2026122402,
        },
    ]
    violations = 0
    all_p_prime = True
    all_r_prime = True
    all_disc_nonzero = True
    all_G_on_curve = True
    all_rG_zero = True
    all_random_on_curve = True
    all_random_r_zero = True
    cert_points_checked = 0
    curves_certified = 0
    trial_seed = 0x2026122410
    control_seed = 0x2026122420
    trials_per_cat = 5
    all_cheon_verified = True
    all_bsgs_baseline_verified = True
    spurious_total = 0
    ratios_within_band = True
    agg = {}
    total_trials = 0
    control_trials = 0
    control_all_verified = True
    control_ops_sum = 0
    control_ratio_sum = 0.0

    for c in curves:
        cid, p, r, a, b, G = c["id"], c["p"], c["r"], c["a"], c["b"], c["G"]
        p_prime = is_prime_deterministic(p)
        r_prime = is_prime_deterministic(r)
        disc_ok = ((4 * a * a * a + 27 * b * b) % p) != 0
        G_ok = is_on_curve(G, p, a, b)
        rG_zero = ec_mul(r, G, p, a) is None
        all_p_prime &= p_prime
        all_r_prime &= r_prime
        all_disc_nonzero &= disc_ok
        all_G_on_curve &= G_ok
        all_rG_zero &= rG_zero
        if not (p_prime and r_prime and disc_ok and G_ok and rG_zero):
            violations += 1
        rng = RNG(c["seed"])
        cps = []
        for _ in range(2):
            P = sample_random_point(p, a, b, rng)
            on = is_on_curve(P, p, a, b)
            rz = ec_mul(r, P, p, a) is None
            all_random_on_curve &= on
            all_random_r_zero &= rz
            cert_points_checked += 1
            if not (on and rz):
                violations += 1
            cps.append(P)
        rzs = [ec_mul(r, P, p, a) is None for P in cps]
        print(
            f"CERT curve={cid} p={p} r={r} a={a} b={b} p_prime={p_prime} "
            f"r_prime={r_prime} witnesses={[2,3,5,7,11,13,17,19,23,29,31,37]} "
            f"disc_nonzero={disc_ok} G_on_curve={G_ok} [r]G=O={rG_zero} "
            f"random_points={cps} [r]R0=O={rzs[0] if len(rzs)>0 else False} "
            f"[r]R1=O={rzs[1] if len(rzs)>1 else False}"
        )
        if p_prime and r_prime and disc_ok and G_ok and rG_zero and len(cps) >= 2:
            curves_certified += 1

        d_targets = {
            "r4": math.isqrt(math.isqrt(r)),
            "r3": iroot3(r),
            "r2": math.isqrt(r),
        }
        trng = RNG(trial_seed + 1000 * cid)
        for cat in ["r4", "r3", "r2"]:
            d0 = d_targets[cat]
            span = max(1, d0 // 50)
            sum_d = 0
            sum_c = 0
            sum_b = 0
            sum_ratio = 0.0
            sum_theory = 0.0
            for t in range(trials_per_cat):
                offset = trng.randrange(2 * span + 1) - span
                d_act = d0 + offset
                if d_act <= 1:
                    d_act = d0
                P = G if (t % 2 == 0) else cps[0]
                Q = ec_mul(d_act, P, p, a)
                inv_d = pow(d_act, -1, r)
                A_expected = ec_mul(inv_d, P, p, a)
                d_rec, A_used, cheon_ops, m_c, spur, y_hit = cheon_mitm(d_act, P, Q, p, a, r)
                spurious_total += spur
                ok_c = (
                    d_rec == d_act
                    and A_used == A_expected
                    and ec_mul(d_rec, P, p, a) == Q
                    and ec_mul(d_rec, A_used, p, a) == P
                )
                if not ok_c:
                    all_cheon_verified = False
                    violations += 1
                b_rec, bsgs_ops, m_b, gj = bsgs(P, Q, p, a, r)
                ok_b = b_rec == d_act and ec_mul(b_rec, P, p, a) == Q
                if not ok_b:
                    all_bsgs_baseline_verified = False
                    violations += 1
                ratio = cheon_ops / bsgs_ops if bsgs_ops else 0.0
                theory = math.sqrt(d_act / r)
                norm_ratio = ratio / theory if theory > 0 else 0.0
                if not (0.3 <= norm_ratio <= 3.5):
                    ratios_within_band = False
                    violations += 1
                sum_d += d_act
                sum_c += cheon_ops
                sum_b += bsgs_ops
                sum_ratio += ratio
                sum_theory += theory
                total_trials += 1
                print(
                    f"TRIAL curve={cid} cat={cat} trial={t} seed={trial_seed} d={d_act} "
                    f"m_c={m_c} giant_steps={y_hit} cheon_ops={cheon_ops} "
                    f"bsgs_ops={bsgs_ops} ratio={ratio:.6g} sqrt_d_over_r={theory:.6g} "
                    f"ratio_over_theory={norm_ratio:.4f} ok_cheon={ok_c} ok_bsgs={ok_b}"
                )
            n = trials_per_cat
            agg[f"c{cid}_{cat}_d_mean"] = round(sum_d / n, 6)
            agg[f"c{cid}_{cat}_cheon_mean_ops"] = round(sum_c / n, 6)
            agg[f"c{cid}_{cat}_bsgs_mean_ops"] = round(sum_b / n, 6)
            agg[f"c{cid}_{cat}_ratio_mean"] = round(sum_ratio / n, 9)
            agg[f"c{cid}_{cat}_theory_sqrt_d_over_r"] = round(sum_theory / n, 9)
            agg[f"c{cid}_{cat}_normalized_ratio"] = round(
                (sum_ratio / n) / (sum_theory / n), 6
            )

        # Auxiliary-degeneration control: fresh full DLP instance via BSGS
        crng = RNG(control_seed + 1000 * cid)
        for t in range(5):
            e = 1 + crng.randrange(r - 1)
            P = G if (t % 2 == 0) else cps[0]
            Qc = ec_mul(e, P, p, a)
            e_rec, ctrl_ops, m_ctrl, gj_ctrl = bsgs(P, Qc, p, a, r)
            ok_ctrl = e_rec == e and ec_mul(e_rec, P, p, a) == Qc
            control_all_verified &= ok_ctrl
            control_trials += 1
            control_ops_sum += ctrl_ops
            control_ratio_sum += ctrl_ops / math.sqrt(r)
            if not ok_ctrl:
                violations += 1
            print(
                f"CONTROL curve={cid} trial={t} seed={control_seed} "
                f"bsgs_ops={ctrl_ops} ops_over_sqrt_r={ctrl_ops/math.sqrt(r):.4f} "
                f"giant_steps={gj_ctrl} ok={ok_ctrl}"
            )

    control_mean_ops = control_ops_sum / control_trials
    control_mean_ratio = control_ratio_sum / control_trials
    control_shows_sqrt_r = 0.5 <= control_mean_ratio <= 3.0
    if not control_shows_sqrt_r:
        violations += 1
    elapsed = time.perf_counter() - start
    ok = (
        violations == 0
        and curves_certified == len(curves)
        and all_p_prime
        and all_r_prime
        and all_disc_nonzero
        and all_G_on_curve
        and all_rG_zero
        and all_random_on_curve
        and all_random_r_zero
        and all_cheon_verified
        and all_bsgs_baseline_verified
        and ratios_within_band
        and control_all_verified
        and control_shows_sqrt_r
    )
    result = {
        "ok": ok,
        "violations": violations,
        "curves_checked": len(curves),
        "curves_certified": curves_certified,
        "certification_points_checked": cert_points_checked,
        "all_p_prime": all_p_prime,
        "all_r_prime": all_r_prime,
        "all_discriminant_nonzero": all_disc_nonzero,
        "all_G_on_curve": all_G_on_curve,
        "all_rG_zero": all_rG_zero,
        "all_random_points_on_curve": all_random_on_curve,
        "all_random_points_r_zero": all_random_r_zero,
        "total_trials": total_trials,
        "trials_per_curve_category": trials_per_cat,
        "all_cheon_recoveries_verified": all_cheon_verified,
        "all_bsgs_baselines_verified": all_bsgs_baseline_verified,
        "spurious_collisions": spurious_total,
        "ratios_within_constant_band": ratios_within_band,
        "control_trials": control_trials,
        "control_all_verified": control_all_verified,
        "control_mean_ops": round(control_mean_ops, 6),
        "control_mean_ops_over_sqrt_r": round(control_mean_ratio, 6),
        "control_shows_sqrt_r": control_shows_sqrt_r,
        "seed_curve1": curves[0]["seed"],
        "seed_curve2": curves[1]["seed"],
        "seed_trials": trial_seed,
        "seed_control": control_seed,
        "experiments_only_no_proof_claim": True,
    }
    result.update(agg)
    print(f"TOTAL_LOCAL_WALL_SECONDS: {elapsed:.3f}")
    print(
        "LABEL: experimental only; experiments do not prove o(sqrt(r)); "
        "proved claims live in R979.S1/S2."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
