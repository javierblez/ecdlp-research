#!/usr/bin/env python3
"""Self-contained pure-stdlib verifier for T-8002 (Cheon-AuxDLP.2).

Exact two-stage Cheon d | (r - 1) BSGS solver on a certified 24-bit prime-order
elliptic curve E/F_p with 4096 | (r - 1) and sqrt(r) ~ 4094.0.

Tests 15 deterministic instances for each required divisor
d in {1, 8, 64, 512, 4096} (75/75 total), plus 15 bonus right-arm instances at
d = 16384 > sqrt(r) to confirm both arms of the U-curve around d ~ sqrt(r).

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json
import math
import time

# Certified 24-bit prime-order elliptic curve E/F_p: y^2 = x^3 - 3*x + 337
P = 16758943          # 24-bit prime, P == 3 (mod 4)
A = P - 3             # a = -3 mod P
B = 337
R = 16760833          # 24-bit prime, R - 1 = 2^14 * 3 * 11 * 31
G = (3, 5474768)      # Generator of E(F_p) of exact prime order R
PRIM_ROOT = 7         # Certified primitive root modulo R

REQUIRED_DIVISORS = (1, 8, 64, 512, 4096)
BONUS_RIGHT_ARM_D = 16384
INSTANCES_PER_D = 15


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0:
        return False
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23):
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


def prime_factors(n: int) -> list:
    facs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            facs.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        facs.append(n)
    return facs


# --- Affine arithmetic (used for certification & final verification) ---

def aff_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


def aff_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 + A) * pow(2 * y1, -1, P) % P
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, P) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def aff_mul(k: int, pt):
    """Exact unreduced affine scalar multiplication [k]*pt (NO k %= R shortcut)."""
    assert k >= 0
    res = None
    cur = pt
    while k > 0:
        if k & 1:
            res = aff_add(res, cur)
        cur = aff_add(cur, cur)
        k >>= 1
    return res


# --- Fast Jacobian arithmetic (a = -3) with exact EC op counter ---

class CurveEngine:
    """Jacobian a = -3 EC engine with 4-bit fixed-base tables and op counter."""

    __slots__ = ("ec_ops",)

    def __init__(self):
        self.ec_ops = 0

    def jac_dbl(self, pt):
        if pt is None:
            return None
        x1, y1, z1 = pt
        if y1 == 0 or z1 == 0:
            return None
        self.ec_ops += 1
        p = P
        z1_2 = (z1 * z1) % p
        m = (3 * (x1 - z1_2) * (x1 + z1_2)) % p
        y1_2 = (y1 * y1) % p
        s = (4 * x1 * y1_2) % p
        x3 = (m * m - 2 * s) % p
        y3 = (m * (s - x3) - 8 * y1_2 * y1_2) % p
        z3 = (2 * y1 * z1) % p
        return (x3, y3, z3)

    def jac_add_mixed(self, jac_p, aff_q):
        """Mixed addition: Jacobian + Affine (Z2 = 1)."""
        if aff_q is None:
            return jac_p
        if jac_p is None:
            return (aff_q[0], aff_q[1], 1)
        x1, y1, z1 = jac_p
        x2, y2 = aff_q
        p = P
        z1_2 = (z1 * z1) % p
        u2 = (x2 * z1_2) % p
        s2 = (y2 * z1_2 % p) * z1 % p
        h = (u2 - x1) % p
        rr = (s2 - y1) % p
        if h == 0:
            if rr == 0:
                return self.jac_dbl(jac_p)
            return None
        self.ec_ops += 1
        h2 = (h * h) % p
        h3 = (h2 * h) % p
        x1h2 = (x1 * h2) % p
        x3 = (rr * rr - h3 - 2 * x1h2) % p
        y3 = (rr * (x1h2 - x3) - y1 * h3) % p
        z3 = (z1 * h) % p
        return (x3, y3, z3)

    def batch_to_affine(self, jac_pts):
        """Convert list of Jacobian points to affine via one Montgomery inversion."""
        p = P
        n = len(jac_pts)
        # Collect non-None points
        idxs = []
        zs = []
        for idx, pt in enumerate(jac_pts):
            if pt is not None and pt[2] != 0:
                idxs.append(idx)
                zs.append(pt[2])
        res = [None] * n
        m = len(zs)
        if m == 0:
            return res
        prods = [0] * m
        acc = 1
        for i in range(m):
            acc = (acc * zs[i]) % p
            prods[i] = acc
        inv_all = pow(acc, -1, p)
        for i in range(m - 1, -1, -1):
            z_inv = (inv_all * prods[i - 1]) % p if i > 0 else inv_all
            inv_all = (inv_all * zs[i]) % p
            x, y, _ = jac_pts[idxs[i]]
            z_inv2 = (z_inv * z_inv) % p
            ax = (x * z_inv2) % p
            ay = (y * z_inv2 % p) * z_inv % p
            res[idxs[i]] = (ax, ay)
        return res

    def build_fixed_base_table(self, base_aff):
        """Precompute 6 windows of 4-bit multiples [w * 16^s] * base_aff (affine)."""
        # 24-bit scalars -> 6 nibbles (6 * 4 = 24 bits)
        jac_pts = []
        cur = (base_aff[0], base_aff[1], 1)
        for _win in range(6):
            # multiples 1..15 of cur
            # First convert cur to affine so we can use mixed adds or general adds;
            # compute 1*cur .. 15*cur using cur_aff
            cur_aff = self.batch_to_affine([cur])[0]
            row = [None] * 16
            row[1] = (cur_aff[0], cur_aff[1], 1)
            for w in range(2, 16):
                row[w] = self.jac_add_mixed(row[w - 1], cur_aff)
            jac_pts.extend(row[1:])
            # Advance cur = 16 * cur via 4 doublings
            cur = self.jac_dbl(cur)
            cur = self.jac_dbl(cur)
            cur = self.jac_dbl(cur)
            cur = self.jac_dbl(cur)
        aff_flat = self.batch_to_affine(jac_pts)
        tables = []
        pos = 0
        for _win in range(6):
            row = [None] + aff_flat[pos:pos + 15]
            pos += 15
            tables.append(row)
        return tables

    def mul_fixed_jac(self, k: int, tables):
        """Compute [k] * base in Jacobian coordinates using 4-bit fixed-base table."""
        acc = None
        for win in range(6):
            nib = (k >> (4 * win)) & 0xF
            if nib:
                acc = self.jac_add_mixed(acc, tables[win][nib])
        return acc

    def jac_mul_aff(self, k: int, pt_aff):
        """Compute [k] * pt_aff in Jacobian coordinates via double-and-add."""
        acc = None
        for bit in range(k.bit_length() - 1, -1, -1):
            acc = self.jac_dbl(acc)
            if (k >> bit) & 1:
                acc = self.jac_add_mixed(acc, pt_aff)
        return acc


def bsgs_exp_subgroup(engine: CurveEngine, base_pt, target_pt, zeta: int, order_sub: int):
    """Solve [zeta^x] * base_pt = target_pt for x in [0, order_sub) via BSGS.

    Returns (x, bsgs_steps, ec_ops_used).
    """
    ops_start = engine.ec_ops
    if order_sub == 1:
        # Only x = 0 possible; verify base_pt == target_pt
        if base_pt == target_pt:
            return 0, 1, engine.ec_ops - ops_start
        raise ValueError("Trivial subgroup mismatch")

    m = math.isqrt(order_sub - 1) + 1
    # Fixed-base tables for base_pt and target_pt (counted honestly in ec_ops!)
    base_tbl = engine.build_fixed_base_table(base_pt)
    target_tbl = engine.build_fixed_base_table(target_pt)

    # Baby steps: B_j = [zeta^j mod R] * base_pt for j = 0 .. m - 1
    baby_jac = [None] * m
    cur_scalar = 1
    for j in range(m):
        baby_jac[j] = engine.mul_fixed_jac(cur_scalar, base_tbl)
        cur_scalar = (cur_scalar * zeta) % R
    baby_aff = engine.batch_to_affine(baby_jac)
    baby_map = {}
    for j, pt in enumerate(baby_aff):
        if pt not in baby_map:
            baby_map[pt] = j

    # Giant steps: Q_i = [zeta^(-i * m) mod R] * target_pt
    # Batch in chunks of 32 for Montgomery inversion while stopping early on match
    inv_zeta_m = pow(pow(zeta, m, R), -1, R)
    num_giants = (order_sub + m - 1) // m
    chunk = min(32, max(1, num_giants // 8))
    cur_g_scalar = 1
    giants_done = 0
    for start in range(0, num_giants, chunk):
        end = min(start + chunk, num_giants)
        g_jac = []
        for _i in range(start, end):
            g_jac.append(engine.mul_fixed_jac(cur_g_scalar, target_tbl))
            cur_g_scalar = (cur_g_scalar * inv_zeta_m) % R
        g_aff = engine.batch_to_affine(g_jac)
        for offset, pt in enumerate(g_aff):
            i = start + offset
            giants_done = i + 1
            if pt in baby_map:
                j = baby_map[pt]
                x = i * m + j
                if x < order_sub:
                    # Exact verification via exponent
                    bsgs_steps = m + giants_done
                    return x, bsgs_steps, engine.ec_ops - ops_start

    raise RuntimeError("BSGS failed to find discrete log in subgroup")


def solve_cheon_instance(d: int, p1, pd):
    """Exact two-stage Cheon solver given (G, P1=[alpha]G, Pd=[alpha^d]G)."""
    q = (R - 1) // d
    zeta_q = pow(PRIM_ROOT, d, R)      # multiplicative order q in F_R^*
    omega_d = pow(PRIM_ROOT, q, R)     # multiplicative order d in F_R^*

    engine = CurveEngine()

    # Stage 1: recover k0 in [0, q) from [zeta_q^k0] * G = Pd
    k0, steps1, ops1 = bsgs_exp_subgroup(engine, G, pd, zeta_q, q)

    # Compute H = [g^k0 mod R] * G
    g_k0 = pow(PRIM_ROOT, k0, R)
    ops_bridge_start = engine.ec_ops
    h_aff = engine.batch_to_affine([engine.jac_mul_aff(g_k0, G)])[0]
    ops_bridge = engine.ec_ops - ops_bridge_start

    # Stage 2: recover k1 in [0, d) from [omega_d^k1] * H = P1
    k1, steps2, ops2 = bsgs_exp_subgroup(engine, h_aff, p1, omega_d, d)

    k = k0 + q * k1
    alpha = pow(PRIM_ROOT, k, R)
    total_steps = steps1 + steps2
    total_ec_ops = ops1 + ops_bridge + ops2
    return alpha, k0, k1, total_steps, total_ec_ops


def deterministic_scalar(d: int, idx: int) -> int:
    """Deterministic non-trivial secret alpha in [2, R - 2] via SHA-256."""
    tag = f"T-8002-cheon-d={d}-idx={idx}".encode("ascii")
    h = int.from_bytes(hashlib.sha256(tag).digest(), "big")
    return 2 + (h % (R - 3))


def main():
    t0 = time.monotonic()
    violations = 0

    # 1. Certify curve parameters, prime order R, 4096 | (R-1), and primitive root g
    if not (is_prime(P) and P.bit_length() == 24):
        violations += 1
    if not (is_prime(R) and R.bit_length() == 24):
        violations += 1
    if (4 * A * A * A + 27 * B * B) % P == 0:
        violations += 1
    if not aff_on_curve(G):
        violations += 1
    # Hasse-bound uniqueness certification: |P + 1 - R| <= 2*sqrt(P), R prime > 4*sqrt(P), [R]G = O
    if abs(P + 1 - R) > 2 * math.isqrt(P):
        violations += 1
    if R <= 4 * math.isqrt(P):
        violations += 1
    neg_g = (G[0], (-G[1]) % P)
    if aff_mul(R, G) is not None or aff_mul(R - 1, G) != neg_g:
        violations += 1
    if (R - 1) % 4096 != 0:
        violations += 1
    facs = prime_factors(R - 1)
    if pow(PRIM_ROOT, R - 1, R) != 1:
        violations += 1
    for pf in facs:
        if pow(PRIM_ROOT, (R - 1) // pf, R) == 1:
            violations += 1

    # 2. Run 15 deterministic instances for each required divisor d in {1, 8, 64, 512, 4096}
    #    plus bonus right-arm divisor d = 16384 to verify U-curve upturn beyond sqrt(R)
    summary_stats = {}
    total_required_solved = 0
    total_required_instances = 0

    all_divisors = list(REQUIRED_DIVISORS) + [BONUS_RIGHT_ARM_D]
    for d in all_divisors:
        assert (R - 1) % d == 0
        q = (R - 1) // d
        steps_list = []
        ops_list = []
        solved_d = 0
        for idx in range(INSTANCES_PER_D):
            alpha_true = deterministic_scalar(d, idx)
            alpha_d_true = pow(alpha_true, d, R)
            p1 = aff_mul(alpha_true, G)
            pd = aff_mul(alpha_d_true, G)

            alpha_rec, k0, k1, total_steps, total_ec_ops = solve_cheon_instance(d, p1, pd)

            ok_alpha = (alpha_rec == alpha_true)
            ok_bounds = (0 <= k0 < q) and (0 <= k1 < d)
            ok_p1 = (aff_mul(alpha_rec, G) == p1)
            ok_pd = (aff_mul(pow(alpha_rec, d, R), G) == pd)
            if ok_alpha and ok_bounds and ok_p1 and ok_pd:
                solved_d += 1
            else:
                violations += 1

            steps_list.append(total_steps)
            ops_list.append(total_ec_ops)

        if d in REQUIRED_DIVISORS:
            total_required_solved += solved_d
            total_required_instances += INSTANCES_PER_D

        theory = math.sqrt(R / d) + math.sqrt(d)
        mean_steps = sum(steps_list) / len(steps_list)
        mean_ops = sum(ops_list) / len(ops_list)
        summary_stats[d] = {
            "q": q,
            "solved": solved_d,
            "theory": theory,
            "mean_steps": mean_steps,
            "mean_ec_ops": mean_ops,
            "steps_ratio": mean_steps / theory,
            "ec_ops_ratio": mean_ops / theory,
        }

    # 3. Verify U-curve minimum at d = 4096 (approx sqrt(R) = 4094.0)
    req_steps = [summary_stats[d]["mean_steps"] for d in REQUIRED_DIVISORS]
    req_ops = [summary_stats[d]["mean_ec_ops"] for d in REQUIRED_DIVISORS]
    req_theory = [summary_stats[d]["theory"] for d in REQUIRED_DIVISORS]

    monotone_down_to_4096_steps = all(req_steps[i] > req_steps[i + 1] for i in range(len(req_steps) - 1))
    monotone_down_to_4096_ops = all(req_ops[i] > req_ops[i + 1] for i in range(len(req_ops) - 1))
    right_arm_upturn_steps = summary_stats[BONUS_RIGHT_ARM_D]["mean_steps"] > summary_stats[4096]["mean_steps"]
    right_arm_upturn_ops = summary_stats[BONUS_RIGHT_ARM_D]["mean_ec_ops"] > summary_stats[4096]["mean_ec_ops"]
    min_d_required_steps = REQUIRED_DIVISORS[req_steps.index(min(req_steps))]
    min_d_required_ops = REQUIRED_DIVISORS[req_ops.index(min(req_ops))]

    if not (monotone_down_to_4096_steps and monotone_down_to_4096_ops):
        violations += 1
    if not (right_arm_upturn_steps and right_arm_upturn_ops):
        violations += 1
    if min_d_required_steps != 4096 or min_d_required_ops != 4096:
        violations += 1
    if total_required_solved != 75:
        violations += 1

    elapsed = time.monotonic() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(f"Curve E/F_{P}: y^2 = x^3 - 3x + {B}, order R = {R} ({R.bit_length()} bits), sqrt(R) = {math.sqrt(R):.2f}, g = {PRIM_ROOT}")
    print(f"{'d':>6} {'q':>10} {'solved':>7} {'sqrt(r/d)+sqrt(d)':>18} {'mean_bsgs_steps':>16} {'steps/theory':>13} {'mean_ec_ops':>13} {'ops/theory':>11}")
    for d in all_divisors:
        st = summary_stats[d]
        tag = " (right-arm)" if d == BONUS_RIGHT_ARM_D else ""
        print(
            f"{d:>6} {st['q']:>10} {st['solved']:>4}/{INSTANCES_PER_D:<2} "
            f"{st['theory']:>18.4f} {st['mean_steps']:>16.2f} {st['steps_ratio']:>13.4f} "
            f"{st['mean_ec_ops']:>13.2f} {st['ec_ops_ratio']:>11.4f}{tag}"
        )

    out = {
        "task": "T-8002",
        "ok": violations == 0,
        "violations": violations,
        "curve_p": P,
        "curve_a_mod_p": A,
        "curve_b": B,
        "curve_r": R,
        "curve_r_bits": R.bit_length(),
        "curve_gx": G[0],
        "curve_gy": G[1],
        "primitive_root_g": PRIM_ROOT,
        "r_minus_1_div_4096": (R - 1) // 4096,
        "required_instances": total_required_instances,
        "required_recovered": total_required_solved,
        "bonus_right_arm_d16384_recovered": summary_stats[BONUS_RIGHT_ARM_D]["solved"],
        "min_divisor_bsgs_steps": min_d_required_steps,
        "min_divisor_ec_ops": min_d_required_ops,
        "u_curve_monotone_down_to_4096": monotone_down_to_4096_steps and monotone_down_to_4096_ops,
        "u_curve_right_arm_upturn_at_16384": right_arm_upturn_steps and right_arm_upturn_ops,
        "speedup_d1_over_d4096_bsgs_steps": round(summary_stats[1]["mean_steps"] / summary_stats[4096]["mean_steps"], 4),
        "speedup_d1_over_d4096_ec_ops": round(summary_stats[1]["mean_ec_ops"] / summary_stats[4096]["mean_ec_ops"], 4),
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    for d in all_divisors:
        st = summary_stats[d]
        out[f"d{d}_recovered"] = st["solved"]
        out[f"d{d}_theory_sqrt_r_div_d_plus_sqrt_d"] = round(st["theory"], 4)
        out[f"d{d}_mean_bsgs_steps"] = round(st["mean_steps"], 4)
        out[f"d{d}_mean_ec_ops"] = round(st["mean_ec_ops"], 4)
        out[f"d{d}_bsgs_steps_over_theory"] = round(st["steps_ratio"], 4)
        out[f"d{d}_ec_ops_over_theory"] = round(st["ec_ops_ratio"], 4)

    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
