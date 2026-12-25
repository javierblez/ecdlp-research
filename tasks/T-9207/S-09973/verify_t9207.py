#!/usr/bin/env python3
"""
Deterministic pure-stdlib verifier for T-9207:
Babai-rounded 2D GLV decomposition distribution on Ethereum BN254.

Evaluates on BN254 (u = 4965661367192848881, E: y^2 = x^3 + 3, G = (1, 2)):
  1. Certifies BN254 prime parameters p(u), r(u), eigenvalue lam(u), unique F_p cube root
     beta with phi(G) = (beta * x_G, y_G) == [lam(u)]G, unreduced [r]G = O and [r - 1]G = -G
     (NO k %= r reduction), and exact Z[omega] short-basis identities for
       v1 = (6*u^2 + 2*u, 6*u^2 + 4*u + 1),
       v2 = (6*u^2 + 4*u + 1, 2*u + 1).
  2. Samples N = 2,000 deterministic distinct scalars k in [1, r - 1] (SEED = 9207) and
     applies three exact-integer Babai GLV decompositions on the same lattice
     Lambda = {(a, b) : a + b*lam == 0 (mod r)}:
       (a) Babai coordinate rounding on (v1, v2) (standard GLV rounding):
           b1 = round(-k*v2b / r), b2 = round(k*v1b / r);
           asymptotic mean E[max(|k1|, |k2|)/sqrt(r)] = 19/48 = 0.395833..., max <= 1.0000.
       (b) Babai nearest-plane rounding on (v1, v2) (exact integer Gram-Schmidt, v1 first):
           asymptotic mean = 3/8 = 0.375000, max <= 0.7500.
       (c) Babai nearest-plane rounding on (v2, v1) (exact integer Gram-Schmidt, shorter v2 first;
           equivalent to coordinate rounding on Gauss-reduced basis (v2, v1 - v2)):
           asymptotic mean = 1/3 = 0.333333..., max <= 0.5000.
     Also checks a dedicated 2,000-scalar strict 254-bit cohort k in [2^253, r - 1] to confirm
     distributional invariance to bit-length filtering.
  3. Verifies exact congruence k1 + k2*lam == k (mod r) on 2,000/2,000 scalars and exact
     unreduced elliptic-curve reconstruction [k]G == [k1]G + [k2]phi(G) on the first 25/25
     scalars for every method.
  4. Computes exact mean, median, p95, and max of max(|k1|, |k2|) / sqrt(r) using exact
     arbitrary-precision integer scaling (Decimal with 50 digits precision) and outputs a
     clear SUPPORTED/REFUTED verdict against mean < 0.45 and max <= 1.01.
"""

from decimal import Decimal, getcontext
import json
import random
import sys
import time


SEED = 9207
N_SCALARS = 2000
N_CURVE_CHECKS = 25
U = 4965661367192848881
B_CURVE = 3
G = (1, 2)
MEAN_THRESHOLD = Decimal("0.45")
MAX_THRESHOLD = Decimal("1.01")


def bn_p(u: int) -> int:
    return 36 * u**4 + 36 * u**3 + 24 * u**2 + 6 * u + 1


def bn_r(u: int) -> int:
    return 36 * u**4 + 36 * u**3 + 18 * u**2 + 6 * u + 1


def bn_lam(u: int) -> int:
    return 36 * u**3 + 18 * u**2 + 6 * u + 1


def is_probable_prime(n: int) -> bool:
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
    while (d & 1) == 0:
        d >>= 1
        s += 1
    bases = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)
    for a in bases:
        if a >= n:
            continue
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


def eisen_norm(a: int, b: int) -> int:
    return a * a - a * b + b * b


def ec_on_curve(P, b: int, p: int) -> bool:
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + b)) % p == 0


def ec_neg(P, p: int):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_unreduced(k: int, P, p: int):
    """Exact unreduced double-and-add scalar multiplication (never reduces k mod r)."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(P, p), p)
    R = None
    Q = P
    n = k
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def find_cube_roots_mod_p(p: int):
    assert (p - 1) % 3 == 0
    exp = (p - 1) // 3
    for g in range(2, 100):
        w = pow(g, exp, p)
        if w != 1:
            w2 = (w * w) % p
            assert (w * w + w + 1) % p == 0
            return w, w2
    raise RuntimeError("No cube root of unity found")


def round_div(num: int, den: int) -> int:
    """Exact nearest-integer division for den > 0 (half-up tie-breaking)."""
    assert den > 0
    return (2 * num + den) // (2 * den)


def babai_coord_v1_v2(k: int, v1, v2, r: int):
    """
    Exact integer Babai coordinate rounding on (v1, v2).
    Since det(v1, v2) = v1a*v2b - v1b*v2a = -r:
      (k, 0) = (-k*v2b/r)*v1 + (k*v1b/r)*v2.
    """
    v1a, v1b = v1
    v2a, v2b = v2
    b1 = round_div(-k * v2b, r)
    b2 = round_div(k * v1b, r)
    k1 = k - b1 * v1a - b2 * v2a
    k2 = -b1 * v1b - b2 * v2b
    return k1, k2


def babai_nearest_plane(k: int, b1, b2):
    """
    Exact integer Babai nearest-plane algorithm on ordered 2D basis (b1, b2).

    Gram-Schmidt orthogonalization in Z^2:
      b1* = b1,  norm1 = ||b1||^2 = b1a^2 + b1b^2
      mu  = <b2, b1> / norm1
      b2* = b2 - mu*b1 = (1/norm1) * (norm1*b2 - <b2, b1>*b1).

    For target t = (k, 0):
      c2 = round( <t, b2*> / ||b2*||^2 )
      Let num2 = <t, norm1*b2 - <b2,b1>*b1> = k*(norm1*b2a - dot*b1a)
      and den2 = ||norm1*b2 - dot*b1||^2 = norm1*(norm1*norm2 - dot^2) = norm1 * det^2.
      Notice norm1 cancels out:
        norm1*b2a - dot*b1a = (b1a^2 + b1b^2)*b2a - (b1a*b2a + b1b*b2b)*b1a
                            = b1b*(b1b*b2a - b1a*b2b) = -b1b * det(b1, b2),
      so <t, b2*> / ||b2*||^2 = -k * b1b / det(b1, b2) = exact second coordinate of t!
      Then t' = t - c2*b2, and
      c1 = round( <t', b1> / ||b1||^2 ),
      residual = t' - c1*b1.
    """
    b1a, b1b = b1
    b2a, b2b = b2
    det = b1a * b2b - b1b * b2a
    if det > 0:
        c2 = round_div(-k * b1b, det)
    else:
        c2 = round_div(k * b1b, -det)
    t1 = k - c2 * b2a
    t2 = -c2 * b2b
    norm1 = b1a * b1a + b1b * b1b
    c1 = round_div(t1 * b1a + t2 * b1b, norm1)
    k1 = t1 - c1 * b1a
    k2 = t2 - c1 * b1b
    return k1, k2


def compute_stats(max_norms, sqrt_r_dec: Decimal):
    """Exact Decimal summary statistics for max(|k1|, |k2|) / sqrt(r)."""
    n = len(max_norms)
    ratios = sorted(Decimal(m) / sqrt_r_dec for m in max_norms)
    mean_val = sum(ratios) / Decimal(n)
    if n % 2 == 1:
        median_val = ratios[n // 2]
    else:
        median_val = (ratios[n // 2 - 1] + ratios[n // 2]) / Decimal(2)
    # Standard linear-interpolated 95th percentile (exact index 0.95*(n-1)) and upper-order p95
    pos = Decimal("0.95") * Decimal(n - 1)
    lo = int(pos)
    hi = min(lo + 1, n - 1)
    frac = pos - Decimal(lo)
    p95_val = ratios[lo] + frac * (ratios[hi] - ratios[lo])
    max_val = ratios[-1]
    min_val = ratios[0]
    var_val = sum((x - mean_val) ** 2 for x in ratios) / Decimal(n - 1)
    se_val = (var_val / Decimal(n)).sqrt()
    return {
        "mean": mean_val,
        "se": se_val,
        "min": min_val,
        "median": median_val,
        "p95": p95_val,
        "max": max_val,
        "max_int": max(max_norms),
    }


def evaluate_method(name: str, decomp_fn, scalars, lam: int, r: int, p: int, phiG, precomputed_kG, sqrt_r_dec: Decimal):
    congruence_ok = 0
    curve_ok = 0
    violations = 0
    max_norms = []
    for idx, k in enumerate(scalars):
        k1, k2 = decomp_fn(k)
        if (k1 + k2 * lam - k) % r == 0:
            congruence_ok += 1
        else:
            violations += 1
        max_norms.append(max(abs(k1), abs(k2)))
        if idx < len(precomputed_kG):
            rhs = ec_add(ec_mul_unreduced(k1, G, p), ec_mul_unreduced(k2, phiG, p), p)
            if rhs == precomputed_kG[idx] and rhs is not None:
                curve_ok += 1
            else:
                violations += 1
    stats = compute_stats(max_norms, sqrt_r_dec)
    mean_ok = stats["mean"] < MEAN_THRESHOLD
    max_ok = stats["max"] <= MAX_THRESHOLD
    return {
        "name": name,
        "congruence_ok": congruence_ok,
        "curve_ok": curve_ok,
        "violations": violations,
        "stats": stats,
        "mean_lt_0_45": mean_ok,
        "max_le_1_01": max_ok,
    }


def main():
    t0 = time.perf_counter()
    getcontext().prec = 60
    violations = 0

    p = bn_p(U)
    r = bn_r(U)
    lam = bn_lam(U)
    v1 = (6 * U * U + 2 * U, 6 * U * U + 4 * U + 1)
    v2 = (6 * U * U + 4 * U + 1, 2 * U + 1)
    sqrt_r_dec = Decimal(r).sqrt()

    # 1. Parameter & algebraic identity certification
    p_prime = is_probable_prime(p)
    r_prime = is_probable_prime(r)
    id_eig = (lam * lam + lam + 1 == 3 * (12 * U * U + 1) * r)
    id_v1 = (v1[0] + v1[1] * lam == (6 * U + 1) * r)
    id_v2 = (v2[0] + v2[1] * lam == 2 * r)
    id_det = (v2[0] * v1[1] - v2[1] * v1[0] == r)
    id_n1 = (eisen_norm(v1[0], v1[1]) == r)
    id_n2 = (eisen_norm(v2[0], v2[1]) == r)
    id_n12 = (eisen_norm(v1[0] - v2[0], v1[1] - v2[1]) == r)
    identities_ok = all((p_prime, r_prime, id_eig, id_v1, id_v2, id_det, id_n1, id_n2, id_n12))
    if not identities_ok:
        violations += 1

    # 2. Curve generator order (unreduced) and unique beta with phi(G) == [lam]G
    g_ok = (
        ec_on_curve(G, B_CURVE, p)
        and ec_mul_unreduced(r, G, p) is None
        and ec_mul_unreduced(r - 1, G, p) == ec_neg(G, p)
    )
    lamG = ec_mul_unreduced(lam, G, p)
    w1, w2 = find_cube_roots_mod_p(p)
    if ((w1 * G[0]) % p, G[1]) == lamG:
        beta = w1
    elif ((w2 * G[0]) % p, G[1]) == lamG:
        beta = w2
    else:
        violations += 1
        raise AssertionError("Neither cube root of unity matches [lam]G")
    phiG = ((beta * G[0]) % p, G[1])
    phi_ok = (
        ec_on_curve(phiG, B_CURVE, p)
        and (beta * beta + beta + 1) % p == 0
        and phiG == lamG
    )
    if not (g_ok and phi_ok):
        violations += 1

    # 3. Deterministic cohort of N = 2,000 distinct scalars k in [1, r - 1]
    rng = random.Random(SEED)
    scalars = []
    seen = set()
    while len(scalars) < N_SCALARS:
        k = rng.randrange(1, r)
        if k not in seen:
            seen.add(k)
            scalars.append(k)
    scalars_254bit_count = sum(1 for k in scalars if k.bit_length() == 254)

    # Secondary strict 254-bit cohort k in [2^253, r - 1] (SEED + 1)
    rng254 = random.Random(SEED + 1)
    scalars_strict254 = []
    seen254 = set()
    while len(scalars_strict254) < N_SCALARS:
        k = rng254.randrange(1 << 253, r)
        if k not in seen254:
            seen254.add(k)
            scalars_strict254.append(k)

    # Precompute unreduced [k]G for the first 25 scalars of primary cohort
    precomputed_kG = [ec_mul_unreduced(k, G, p) for k in scalars[:N_CURVE_CHECKS]]

    # 4. Evaluate all three exact Babai variants on primary cohort
    res_coord = evaluate_method(
        "babai_coord_v1_v2",
        lambda k: babai_coord_v1_v2(k, v1, v2, r),
        scalars,
        lam,
        r,
        p,
        phiG,
        precomputed_kG,
        sqrt_r_dec,
    )
    res_np_v1_v2 = evaluate_method(
        "babai_nearest_plane_v1_v2",
        lambda k: babai_nearest_plane(k, v1, v2),
        scalars,
        lam,
        r,
        p,
        phiG,
        precomputed_kG,
        sqrt_r_dec,
    )
    res_np_v2_v1 = evaluate_method(
        "babai_nearest_plane_v2_v1",
        lambda k: babai_nearest_plane(k, v2, v1),
        scalars,
        lam,
        r,
        p,
        phiG,
        precomputed_kG,
        sqrt_r_dec,
    )

    # Also verify congruence + distribution on strict 254-bit cohort (no extra curve muls needed)
    res_coord_s254 = evaluate_method(
        "babai_coord_v1_v2_strict254",
        lambda k: babai_coord_v1_v2(k, v1, v2, r),
        scalars_strict254,
        lam,
        r,
        p,
        phiG,
        [],
        sqrt_r_dec,
    )
    res_np_v1_v2_s254 = evaluate_method(
        "babai_np_v1_v2_strict254",
        lambda k: babai_nearest_plane(k, v1, v2),
        scalars_strict254,
        lam,
        r,
        p,
        phiG,
        [],
        sqrt_r_dec,
    )
    res_np_v2_v1_s254 = evaluate_method(
        "babai_np_v2_v1_strict254",
        lambda k: babai_nearest_plane(k, v2, v1),
        scalars_strict254,
        lam,
        r,
        p,
        phiG,
        [],
        sqrt_r_dec,
    )

    for res in (res_coord, res_np_v1_v2, res_np_v2_v1, res_coord_s254, res_np_v1_v2_s254, res_np_v2_v1_s254):
        violations += res["violations"]

    all_supported = all(
        r_item["mean_lt_0_45"] and r_item["max_le_1_01"]
        for r_item in (res_coord, res_np_v1_v2, res_np_v2_v1, res_coord_s254, res_np_v1_v2_s254, res_np_v2_v1_s254)
    )
    verdict = "SUPPORTED" if all_supported else "REFUTED"

    all_ok = (
        violations == 0
        and identities_ok
        and g_ok
        and phi_ok
        and all_supported
        and res_coord["congruence_ok"] == N_SCALARS
        and res_coord["curve_ok"] == N_CURVE_CHECKS
        and res_np_v1_v2["congruence_ok"] == N_SCALARS
        and res_np_v1_v2["curve_ok"] == N_CURVE_CHECKS
        and res_np_v2_v1["congruence_ok"] == N_SCALARS
        and res_np_v2_v1["curve_ok"] == N_CURVE_CHECKS
        and res_coord_s254["congruence_ok"] == N_SCALARS
        and res_np_v1_v2_s254["congruence_ok"] == N_SCALARS
        and res_np_v2_v1_s254["congruence_ok"] == N_SCALARS
    )
    assert all_ok

    def f6(d: Decimal) -> float:
        return round(float(d), 6)

    out = {
        "task_id": "T-9207",
        "seed": SEED,
        "n_scalars": N_SCALARS,
        "n_curve_checks": N_CURVE_CHECKS,
        "primary_254bit_count": scalars_254bit_count,
        "bn254_u": str(U),
        "bn254_p": str(p),
        "bn254_r": str(r),
        "bn254_lam": str(lam),
        "bn254_beta": str(beta),
        "bn254_sqrt_r_floor": str(int(sqrt_r_dec)),
        "identities_and_primality_ok": identities_ok,
        "g_order_r_unreduced_ok": g_ok,
        "phi_eq_lam_g_ok": phi_ok,
        # Method 1: Babai coordinate rounding on (v1, v2) [theory mean = 19/48 = 0.395833, max <= 1.0000]
        "coord_v1_v2_congruence_ok": res_coord["congruence_ok"],
        "coord_v1_v2_curve_ok": res_coord["curve_ok"],
        "coord_v1_v2_mean": f6(res_coord["stats"]["mean"]),
        "coord_v1_v2_se": f6(res_coord["stats"]["se"]),
        "coord_v1_v2_median": f6(res_coord["stats"]["median"]),
        "coord_v1_v2_p95": f6(res_coord["stats"]["p95"]),
        "coord_v1_v2_max": f6(res_coord["stats"]["max"]),
        "coord_v1_v2_theory_mean": round(19.0 / 48.0, 6),
        # Method 2: Babai nearest-plane on (v1, v2) [theory mean = 3/8 = 0.375000, max <= 0.7500]
        "np_v1_v2_congruence_ok": res_np_v1_v2["congruence_ok"],
        "np_v1_v2_curve_ok": res_np_v1_v2["curve_ok"],
        "np_v1_v2_mean": f6(res_np_v1_v2["stats"]["mean"]),
        "np_v1_v2_se": f6(res_np_v1_v2["stats"]["se"]),
        "np_v1_v2_median": f6(res_np_v1_v2["stats"]["median"]),
        "np_v1_v2_p95": f6(res_np_v1_v2["stats"]["p95"]),
        "np_v1_v2_max": f6(res_np_v1_v2["stats"]["max"]),
        "np_v1_v2_theory_mean": 0.375,
        # Method 3: Babai nearest-plane on (v2, v1) [theory mean = 1/3 = 0.333333, max <= 0.5000]
        "np_v2_v1_congruence_ok": res_np_v2_v1["congruence_ok"],
        "np_v2_v1_curve_ok": res_np_v2_v1["curve_ok"],
        "np_v2_v1_mean": f6(res_np_v2_v1["stats"]["mean"]),
        "np_v2_v1_se": f6(res_np_v2_v1["stats"]["se"]),
        "np_v2_v1_median": f6(res_np_v2_v1["stats"]["median"]),
        "np_v2_v1_p95": f6(res_np_v2_v1["stats"]["p95"]),
        "np_v2_v1_max": f6(res_np_v2_v1["stats"]["max"]),
        "np_v2_v1_theory_mean": round(1.0 / 3.0, 6),
        # Strict 254-bit cohort cross-check
        "strict254_coord_v1_v2_mean": f6(res_coord_s254["stats"]["mean"]),
        "strict254_coord_v1_v2_max": f6(res_coord_s254["stats"]["max"]),
        "strict254_np_v1_v2_mean": f6(res_np_v1_v2_s254["stats"]["mean"]),
        "strict254_np_v1_v2_max": f6(res_np_v1_v2_s254["stats"]["max"]),
        "strict254_np_v2_v1_mean": f6(res_np_v2_v1_s254["stats"]["mean"]),
        "strict254_np_v2_v1_max": f6(res_np_v2_v1_s254["stats"]["max"]),
        "mean_threshold": 0.45,
        "max_threshold": 1.01,
        "all_variants_supported": all_supported,
        "verdict": verdict,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "ok": all_ok,
    }

    elapsed = time.perf_counter() - t0
    print(
        f"[verify_t9207.py] BN254 GLV (N={N_SCALARS}, curve={N_CURVE_CHECKS}): "
        f"coord(v1,v2) mean={out['coord_v1_v2_mean']:.6f} med={out['coord_v1_v2_median']:.6f} "
        f"p95={out['coord_v1_v2_p95']:.6f} max={out['coord_v1_v2_max']:.6f}; "
        f"NP(v1,v2) mean={out['np_v1_v2_mean']:.6f} med={out['np_v1_v2_median']:.6f} "
        f"p95={out['np_v1_v2_p95']:.6f} max={out['np_v1_v2_max']:.6f}; "
        f"NP(v2,v1) mean={out['np_v2_v1_mean']:.6f} med={out['np_v2_v1_median']:.6f} "
        f"p95={out['np_v2_v1_p95']:.6f} max={out['np_v2_v1_max']:.6f}; "
        f"verdict={verdict}, violations={violations}, elapsed={elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
