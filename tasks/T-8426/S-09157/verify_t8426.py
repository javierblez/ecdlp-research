#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8426:
GLV 2D Babai-rounded decomposition norm vs. exact 2D CVP on j=0 curves.

Explicit curves (all parameters inline):
  32-bit:  p=3930265903, n=3930388927, E: y^2=x^3+31,
           beta=2406342621, lambda=2015656152, G=(1,3522797173)
  64-bit:  p=14623826011678080643, n=14623826019325082047, E: y^2=x^3+2,
           beta=6992681814643591829, lambda=4067251518367316926,
           G=(2,6422385271971220536)
  96-bit:  p=60692910889642499156050117933,
           n=60692910889642991757033309481, E: y^2=x^3+13,
           beta=16392620268085707364153120963,
           lambda=12702072828808293400136272786,
           G=(2,25719555708231324571554289299)
  128-bit: p=306785114220052153230174202520599130527,
           n=306785114220052153195186468284821747389, E: y^2=x^3+3,
           beta=235932948012995590780835653306711928087,
           lambda=114429916967759439779598736552144447805, G=(1,2)
  256-bit secp256k1: p=2^256-(2^32+977), n=0xFFFFFFFF...4141,
           E: y^2=x^3+7, lambda and beta as standard GLV constants, G standard.

For each curve:
  - computes the exact reduced GLV kernel lattice basis (a1,b1),(a2,b2)
    satisfying a_i+b_i*lambda=0 (mod n) and det=n, using the extended
    Euclidean algorithm on (n,lambda) followed by exact 2D Gauss reduction;
  - across 5,000 deterministic random scalars k in [1,n-1] computes Babai
    coefficients c1=round(b2*k/n), c2=round(-b1*k/n), residual
    (k1,k2)=(k,0)-c1*(a1,b1)-c2*(a2,b2), verifies k1+k2*lambda=k mod n,
    and records max(|k1|,|k2|)/sqrt(n) quantiles and exact-threshold counts
    (3*max^2 <= n and max^2 <= n, avoiding floating-point threshold errors);
  - computes exact 2D CVP by checking all 9 neighbors (c1+d1,c2+d2) with
    d1,d2 in {-1,0,1}, minimizing Euclidean squared norm, and reports the
    Babai-vs-CVP joint scalar bit-length gap
    max(ceil(log2|k1|),ceil(log2|k2|)) (same for CVP);
  - on 200 deterministic samples per curve, verifies point equality
    [k1]G + [k2]phi(G) = [k]G with phi(x,y)=(beta*x,y).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only; no
general o(sqrt(n)) ECDLP or cryptographic security claim.
"""
import hashlib
import json
import math
import random

P_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N_SECP = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
LAM_SECP = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72
BETA_SECP = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
G_SECP = (
    0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798,
    0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8,
)

CURVES = [
    (32, 3930265903, 3930388927, 31, 2406342621, 2015656152,
     (1, 3522797173)),
    (64, 14623826011678080643, 14623826019325082047, 2,
     6992681814643591829, 4067251518367316926,
     (2, 6422385271971220536)),
    (96, 60692910889642499156050117933, 60692910889642991757033309481, 13,
     16392620268085707364153120963,
     12702072828808293400136272786,
     (2, 25719555708231324571554289299)),
    (128, 306785114220052153230174202520599130527,
     306785114220052153195186468284821747389, 3,
     235932948012995590780835653306711928087,
     114429916967759439779598736552144447805, (1, 2)),
    (256, P_SECP, N_SECP, 7, BETA_SECP, LAM_SECP, G_SECP),
]
SAMPLES = 5000
POINT_CHECKS = 200
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    if n < (1 << 64):
        bases = (2, 325, 9375, 28178, 450775, 9780504, 1795265022)
    else:
        bases = SMALL_BASES
    for a in bases:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def ec_add(Pt, Qt, p):
    if Pt is None:
        return Qt
    if Qt is None:
        return Pt
    x1, y1 = Pt
    x2, y2 = Qt
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_neg(Pt, p):
    if Pt is None:
        return None
    return (Pt[0], (-Pt[1]) % p)


def ec_mul(k, Pt, p):
    acc = None
    cur = Pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return acc


def nearest_ratio(num, den):
    if num >= 0:
        return (2 * num + den) // (2 * den)
    return -((2 * (-num) + den) // (2 * den))


def eea_kernel_vectors(n, lam):
    """Extended Euclidean algorithm on (n,lambda).

    Maintains r_i = s_i*n + t_i*lam; then v_i=(r_i,-t_i) satisfies
    v_i[0] + v_i[1]*lam = s_i*n, hence lies in the GLV kernel lattice.
    """
    r0, s0, t0 = n, 1, 0
    r1, s1, t1 = lam, 0, 1
    vecs = [(r0, -t0), (r1, -t1)]
    while r1 != 0:
        q = r0 // r1
        r0, r1 = r1, r0 - q * r1
        s0, s1 = s1, s0 - q * s1
        t0, t1 = t1, t0 - q * t1
        vecs.append((r1, -t1))
    return vecs


def gauss_reduce(v1, v2):
    def dot(a, b):
        return a[0] * b[0] + a[1] * b[1]

    while True:
        if dot(v2, v2) < dot(v1, v1):
            v1, v2 = v2, v1
        q = nearest_ratio(dot(v1, v2), dot(v1, v1))
        if q == 0:
            break
        v2 = (v2[0] - q * v1[0], v2[1] - q * v1[1])
    return v1, v2


def glv_reduced_basis(n, lam):
    vecs = eea_kernel_vectors(n, lam)
    best = None
    for i in range(len(vecs) - 1):
        v1, v2 = vecs[i], vecs[i + 1]
        det = v1[0] * v2[1] - v1[1] * v2[0]
        if abs(det) != n:
            continue
        w1, w2 = gauss_reduce(v1, v2)
        d2 = w1[0] * w2[1] - w1[1] * w2[0]
        if d2 < 0:
            w1, w2 = w2, w1
            d2 = -d2
        score = max(w1[0] * w1[0] + w1[1] * w1[1],
                    w2[0] * w2[0] + w2[1] * w2[1])
        if d2 == n and (best is None or score < best[0]):
            best = (score, w1, w2)
    if best is None:
        raise ValueError("failed to find GLV reduced basis")
    return best[1], best[2]


def ceil_log2_abs(x):
    a = abs(x)
    if a <= 1:
        return 0
    return (a - 1).bit_length()


def nearest_rank(sorted_vals, q):
    n = len(sorted_vals)
    idx = int(math.ceil(q * n)) - 1
    idx = max(0, min(n - 1, idx))
    return sorted_vals[idx]


def analyze_curve(bits, p, n, b_curve, beta, lam, G):
    violations = 0
    prime_ok = is_probable_prime(p) and is_probable_prime(n)
    root_ok = (
        (lam * lam + lam + 1) % n == 0
        and (beta * beta + beta + 1) % p == 0
        and beta != 1
    )
    g_on = (G[1] * G[1] - (G[0] ** 3 + b_curve)) % p == 0
    phiG = (beta * G[0] % p, G[1])
    phi_matches = ec_mul(lam, G, p) == phiG
    nG_O = ec_mul(n, G, p) is None
    nm1G_neg = ec_mul(n - 1, G, p) == ec_neg(G, p)
    curve_ok = prime_ok and root_ok and g_on and phi_matches and nG_O and nm1G_neg
    if not curve_ok:
        violations += 1

    v1, v2 = glv_reduced_basis(n, lam)
    a1, b1 = v1
    a2, b2 = v2
    det = a1 * b2 - a2 * b1
    basis_ok = (
        det == n
        and (a1 + b1 * lam) % n == 0
        and (a2 + b2 * lam) % n == 0
    )
    if not basis_ok:
        violations += 1

    rng = random.Random(842600 + bits)
    ratios = []
    congruence_ok = 0
    pass95_count = 0
    pass_sqrt_count = 0
    cvp_better = 0
    bd_counts = {}
    max_abs_bd = 0
    point_ok = 0

    for idx in range(SAMPLES):
        k = 1 + rng.randrange(n - 1)
        c1 = nearest_ratio(b2 * k, n)
        c2 = nearest_ratio(-b1 * k, n)
        k1 = k - c1 * a1 - c2 * a2
        k2 = -c1 * b1 - c2 * b2
        if (k1 + k2 * lam - k) % n == 0:
            congruence_ok += 1
        else:
            violations += 1
        mx = max(abs(k1), abs(k2))
        ratios.append(mx / math.sqrt(n))
        if 3 * mx * mx <= n:
            pass95_count += 1
        if mx * mx <= n:
            pass_sqrt_count += 1
        best_norm = k1 * k1 + k2 * k2
        best_k1, best_k2 = k1, k2
        for d1 in (-1, 0, 1):
            for d2 in (-1, 0, 1):
                cc1 = c1 + d1
                cc2 = c2 + d2
                q1 = k - cc1 * a1 - cc2 * a2
                q2 = -cc1 * b1 - cc2 * b2
                nrm = q1 * q1 + q2 * q2
                if nrm < best_norm:
                    best_norm = nrm
                    best_k1, best_k2 = q1, q2
        if best_norm < k1 * k1 + k2 * k2:
            cvp_better += 1
        jb = max(ceil_log2_abs(k1), ceil_log2_abs(k2))
        jc = max(ceil_log2_abs(best_k1), ceil_log2_abs(best_k2))
        diff = jb - jc
        bd_counts[diff] = bd_counts.get(diff, 0) + 1
        max_abs_bd = max(max_abs_bd, abs(diff))

    for pidx in range(POINT_CHECKS):
        h = hashlib.sha256(f"T-8426:point:{bits}:{pidx}".encode("ascii")).digest()
        kk = 1 + (int.from_bytes(h, "big") % (n - 1))
        c1p = nearest_ratio(b2 * kk, n)
        c2p = nearest_ratio(-b1 * kk, n)
        r1 = kk - c1p * a1 - c2p * a2
        r2 = -c1p * b1 - c2p * b2
        lhs = ec_add(
            ec_mul(r1 % n, G, p),
            ec_mul(r2 % n, phiG, p),
            p,
        )
        rhs = ec_mul(kk % n, G, p)
        if lhs == rhs:
            point_ok += 1
        else:
            violations += 1

    ratios.sort()
    summary = {
        "bits": bits,
        "B": b_curve,
        "p": hex(p),
        "n": hex(n),
        "beta": hex(beta),
        "lam": hex(lam),
        "Gx": hex(G[0]),
        "Gy": hex(G[1]),
        "a1": hex(a1),
        "b1": hex(b1),
        "a2": hex(a2),
        "b2": hex(b2),
        "basis_ok": basis_ok,
        "curve_ok": curve_ok,
        "congruence_ok": congruence_ok,
        "pass95": pass95_count,
        "pass_sqrt": pass_sqrt_count,
        "pass95_rate": round(pass95_count / SAMPLES, 6),
        "pass_sqrt_rate": round(pass_sqrt_count / SAMPLES, 6),
        "q50": round(nearest_rank(ratios, 0.5), 6),
        "q90": round(nearest_rank(ratios, 0.9), 6),
        "q95": round(nearest_rank(ratios, 0.95), 6),
        "q99": round(nearest_rank(ratios, 0.99), 6),
        "max_ratio": round(ratios[-1], 6),
        "bd_neg1": bd_counts.get(-1, 0),
        "bd0": bd_counts.get(0, 0),
        "bd1": bd_counts.get(1, 0),
        "bd_other": sum(v for k, v in bd_counts.items() if k not in (-1, 0, 1)),
        "max_abs_bitgap": max_abs_bd,
        "cvp_better": cvp_better,
        "point_checks": POINT_CHECKS,
        "point_ok": point_ok,
        "violations": violations,
    }
    return summary, violations


def main():
    violations = 0
    out = {
        "task_id": "T-8426",
        "curves_tested": len(CURVES),
        "samples_per_curve": SAMPLES,
        "point_checks_per_curve": POINT_CHECKS,
        "no_o_sqrt_n_general_ecdlp_claim": True,
    }
    all_curve_ok = True
    all_basis_ok = True
    all_congruence_ok = True
    all_point_ok = True
    all_pass95_ge_95pct = True
    all_pass_sqrt_100pct = True
    all_bitgap_le_1 = True
    total_congruence = 0
    total_points = 0
    total_points_ok = 0

    for cidx, curve in enumerate(CURVES):
        rep, v = analyze_curve(*curve)
        violations += v
        prefix = f"c{cidx}"
        for key, val in rep.items():
            if key in ("bits", "B", "congruence_ok", "pass95", "pass_sqrt",
                       "pass95_rate", "pass_sqrt_rate", "q50", "q90", "q95",
                       "q99", "max_ratio", "bd_neg1", "bd0", "bd1", "bd_other",
                       "max_abs_bitgap", "cvp_better", "point_checks", "point_ok"):
                continue
            out[f"{prefix}_{key}"] = val
        out[f"{prefix}_bits"] = rep["bits"]
        out[f"{prefix}_B"] = rep["B"]
        out[f"{prefix}_congruence_ok"] = rep["congruence_ok"]
        out[f"{prefix}_pass95"] = rep["pass95"]
        out[f"{prefix}_pass_sqrt"] = rep["pass_sqrt"]
        out[f"{prefix}_pass95_rate"] = rep["pass95_rate"]
        out[f"{prefix}_pass_sqrt_rate"] = rep["pass_sqrt_rate"]
        out[f"{prefix}_q50"] = rep["q50"]
        out[f"{prefix}_q90"] = rep["q90"]
        out[f"{prefix}_q95"] = rep["q95"]
        out[f"{prefix}_q99"] = rep["q99"]
        out[f"{prefix}_max_ratio"] = rep["max_ratio"]
        out[f"{prefix}_bd_neg1"] = rep["bd_neg1"]
        out[f"{prefix}_bd0"] = rep["bd0"]
        out[f"{prefix}_bd1"] = rep["bd1"]
        out[f"{prefix}_bd_other"] = rep["bd_other"]
        out[f"{prefix}_max_abs_bitgap"] = rep["max_abs_bitgap"]
        out[f"{prefix}_cvp_better"] = rep["cvp_better"]
        out[f"{prefix}_point_ok"] = rep["point_ok"]

        all_curve_ok = all_curve_ok and rep["curve_ok"]
        all_basis_ok = all_basis_ok and rep["basis_ok"]
        all_congruence_ok = all_congruence_ok and rep["congruence_ok"] == SAMPLES
        all_point_ok = all_point_ok and rep["point_ok"] == POINT_CHECKS
        all_pass95_ge_95pct = all_pass95_ge_95pct and rep["pass95_rate"] >= 0.95
        all_pass_sqrt_100pct = all_pass_sqrt_100pct and rep["pass_sqrt"] == SAMPLES
        all_bitgap_le_1 = all_bitgap_le_1 and rep["max_abs_bitgap"] <= 1
        total_congruence += rep["congruence_ok"]
        total_points += rep["point_checks"]
        total_points_ok += rep["point_ok"]

    out["all_curve_checks_ok"] = all_curve_ok
    out["all_basis_kernel_det_ok"] = all_basis_ok
    out["all_scalar_congruences_ok"] = all_congruence_ok
    out["scalar_congruences_total"] = total_congruence
    out["all_point_equalities_ok"] = all_point_ok
    out["point_checks_total"] = total_points
    out["point_equalities_ok_total"] = total_points_ok
    out["all_curves_pass95_ge_95pct"] = all_pass95_ge_95pct
    out["all_curves_pass_sqrt_100pct"] = all_pass_sqrt_100pct
    out["all_bitgaps_within_1_bit"] = all_bitgap_le_1
    hypothesis_supported = (
        all_curve_ok
        and all_basis_ok
        and all_congruence_ok
        and all_point_ok
        and all_pass95_ge_95pct
        and all_pass_sqrt_100pct
        and all_bitgap_le_1
        and violations == 0
    )
    out["hypothesis_supported"] = hypothesis_supported
    out["violations"] = violations
    out["ok"] = violations == 0

    print("T-8426 GLV 2D Babai vs exact 2D CVP verifier: 4 j=0 curves (32/64/96/128-bit) + secp256k1.")
    for i, curve in enumerate(CURVES):
        bits = curve[0]
        print(
            f"c{i} bits={bits}: pass95={out[f'c{i}_pass95_rate']:.4f}, "
            f"pass_sqrt={out[f'c{i}_pass_sqrt_rate']:.4f}, "
            f"max_ratio={out[f'c{i}_max_ratio']}, "
            f"max_bitgap={out[f'c{i}_max_abs_bitgap']}, "
            f"point_ok={out[f'c{i}_point_ok']}/{POINT_CHECKS}"
        )
    compact_json = json.dumps(out, sort_keys=True, separators=(",", ":"))
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact_json)}")
    print("ECDLP_RESULT_JSON:", compact_json)


if __name__ == "__main__":
    main()
