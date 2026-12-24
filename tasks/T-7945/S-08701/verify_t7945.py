#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7945: Miller-loop Tate pairing on a
24-bit supersingular k=2 curve y^2 = x^3 + x with vs. without vertical-line
denominator elimination.

Uses p = 16776763 (24-bit prime, p == 3 mod 4), p + 1 = 4*r with
r = 4194191 prime, E: y^2 = x^3 + x, and the distortion map
psi(x, y) = (-x, i*y) over F_{p^2} = F_p[i]/(i^2 + 1).

Verifies 50/50 bit-exact equality of reduced Tate pairing values with full
Miller vertical denominators vs. denominator-eliminated line-only Miller loop,
and reports exact F_{p^2} multiplication/inversion counts.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Finite-field pairing
arithmetic only; no o(sqrt(r)) or security proof claim.
"""
import json
import random

# --- Inline 24-bit supersingular k=2 curve parameters ---
P = 16776763
R = 4194191
# p + 1 = 4*R, E: y^2 = x^3 + x, a = 1
CURVE_A = 1
# Base generator of the order-R subgroup: G = [4](2, 2087558)
G = (6178961, 5370781)
# Distortion map uses F_{p^2}=F_p[i]/(i^2+1), p == 3 mod 4
I2 = (-1) % P


class Fp2Ctx:
    """F_{p^2} arithmetic with exact multiplication/inversion counters."""

    __slots__ = ("p", "muls", "invs", "sqs")

    def __init__(self, p):
        self.p = p
        self.muls = 0
        self.invs = 0
        self.sqs = 0

    def add(self, x, y):
        p = self.p
        return ((x[0] + y[0]) % p, (x[1] + y[1]) % p)

    def sub(self, x, y):
        p = self.p
        return ((x[0] - y[0]) % p, (x[1] - y[1]) % p)

    def neg(self, x):
        p = self.p
        return ((-x[0]) % p, (-x[1]) % p)

    def mul(self, x, y):
        self.muls += 1
        p = self.p
        a, b = x
        c, d = y
        return ((a * c - b * d) % p, (a * d + b * c) % p)

    def sq(self, x):
        self.sqs += 1
        self.muls += 1
        p = self.p
        a, b = x
        return ((a * a - b * b) % p, (2 * a * b) % p)

    def inv(self, x):
        self.invs += 1
        p = self.p
        a, b = x
        norm = (a * a + b * b) % p
        if norm == 0:
            raise ZeroDivisionError("Fp2 zero inverse")
        inv_norm = pow(norm, -1, p)
        return ((a * inv_norm) % p, (-b * inv_norm) % p)

    def pow(self, x, e):
        res = (1, 0)
        cur = x
        while e > 0:
            if e & 1:
                res = self.mul(res, cur)
            cur = self.sq(cur)
            e >>= 1
        return res

    def scalar_mul_base(self, c, x):
        p = self.p
        return ((c * x[0]) % p, (c * x[1]) % p)


def fp2_is_on_curve(ctx, X, Y):
    """Check Y^2 = X^3 + X over F_{p^2}."""
    p = P
    lhs = ctx.sq(Y)
    X2 = ctx.sq(X)
    X3 = ctx.mul(X2, X)
    rhs = ((X3[0] + X[0]) % p, (X3[1] + X[1]) % p)
    return lhs == rhs


# --- Base-field curve arithmetic for E(F_p): y^2 = x^3 + x ---
def ec_add(P1, P2):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = ((3 * x1 * x1 + CURVE_A) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul(k, Q):
    k %= R
    Rpt = None
    cur = Q
    while k > 0:
        if k & 1:
            Rpt = ec_add(Rpt, cur)
        cur = ec_add(cur, cur)
        k >>= 1
    return Rpt





def miller_tate(ctx, P_pt, Q_pt, eliminate_denom: bool):
    """Compute reduced Tate pairing t_r(P, psi(Q)) with optional denominator
    elimination.  P_pt,Q_pt are in E(F_p)[r]; psi(Q)=(-x_Q, i*y_Q)."""
    # Q' = psi(Q) in F_{p^2}
    xq, yq = Q_pt
    XQ = ((-xq) % P, 0)
    YQ = (0, yq % P)
    # verify distortion point on curve
    if not fp2_is_on_curve(ctx, XQ, YQ):
        raise RuntimeError("distortion point not on curve")
    f = (1, 0)
    T = P_pt
    bits = bin(R)[3:]  # exclude leading 1
    loop_muls_start = ctx.muls
    loop_invs_start = ctx.invs
    denoms = []

    def line_eval(xT, yT, lam):
        """l(Q) = y_Q - y_T - lam*(x_Q - x_T), all Fp2."""
        lam_f2 = (lam % P, 0)
        xT_f2 = (xT % P, 0)
        yT_f2 = (yT % P, 0)
        dx = ctx.sub(XQ, xT_f2)
        prod = ctx.mul(lam_f2, dx)
        return ctx.sub(ctx.sub(YQ, yT_f2), prod)

    for bit in bits:
        # Doubling step: T -> 2T, always 2T != O during loop
        x1, y1 = T
        lam = ((3 * x1 * x1 + CURVE_A) * pow((2 * y1) % P, -1, P)) % P
        x2 = (lam * lam - 2 * x1) % P
        y2 = (lam * (x1 - x2) - y1) % P
        lval = line_eval(x1, y1, lam)
        f = ctx.sq(f)
        if eliminate_denom:
            # denominator-eliminated: omit vertical v_{2T}(Q)
            f = ctx.mul(f, lval)
        else:
            v2 = ctx.sub(XQ, (x2, 0))
            denoms.append(v2)
            f = ctx.mul(f, ctx.mul(lval, ctx.inv(v2)))
        T = (x2, y2)
        if bit == "1":
            if T == (P_pt[0], (-P_pt[1]) % P):
                # T = -P, so T + P = O and l_{T,P} is vertical x - x_T.
                # Keep this line numerator in both variants (it is in F_p^*
                # and harmless under final exponentiation); v_O = 1.
                lv = ctx.sub(XQ, (T[0], 0))
                f = ctx.mul(f, lv)
                T = None
            else:
                x1, y1 = T
                xp, yp = P_pt
                lam = ((yp - y1) * pow((xp - x1) % P, -1, P)) % P
                x3 = (lam * lam - x1 - xp) % P
                y3 = (lam * (x1 - x3) - y1) % P
                lval = line_eval(x1, y1, lam)
                if eliminate_denom:
                    f = ctx.mul(f, lval)
                else:
                    v3 = ctx.sub(XQ, (x3, 0))
                    denoms.append(v3)
                    f = ctx.mul(f, ctx.mul(lval, ctx.inv(v3)))
                T = (x3, y3)
    if T is not None:
        raise RuntimeError("Miller loop ended at non-infinity T")
    loop_muls = ctx.muls - loop_muls_start
    loop_invs = ctx.invs - loop_invs_start
    # Final exponentiation (p^2 - 1)/r
    exp = (P * P - 1) // R
    out = ctx.pow(f, exp)
    return out, loop_muls, loop_invs, denoms


def main():
    violations = 0
    # Parameter certification
    if P.bit_length() != 24 or P % 4 != 3 or P + 1 != 4 * R:
        violations += 1
    # primality checks (deterministic small bases)
    def is_prime(n):
        if n < 2:
            return False
        for sp in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
            if n == sp:
                return True
            if n % sp == 0:
                return False
        d, s = n - 1, 0
        while d % 2 == 0:
            d //= 2
            s += 1
        for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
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

    if not (is_prime(P) and is_prime(R)):
        violations += 1
    if (G[1] * G[1] - (pow(G[0], 3, P) + G[0])) % P != 0:
        violations += 1
    if ec_mul(R, G) is not None:
        violations += 1
    if ec_mul(R - 1, G) != (G[0], (-G[1]) % P):
        violations += 1

    # 50 deterministic pairs (P_i, Q_i) in E(F_p)[r]
    rng = random.Random(79452026)
    trials = 50
    pairs_checked = 0
    exact_equal = 0
    nontrivial = 0
    torsion_checks = 0
    denom_checks = 0
    denom_in_fp_nonzero = 0
    denom_killed = 0
    bilinear_checks = 0
    bilinear_matches = 0
    exp = (P * P - 1) // R
    # Base pairing value e(G, psi(G)) for bilinearity cross-checks.
    base_val, _, _, _ = miller_tate(Fp2Ctx(P), G, G, eliminate_denom=True)
    full_loop_muls_total = 0
    full_loop_invs_total = 0
    elim_loop_muls_total = 0
    elim_loop_invs_total = 0
    full_total_muls_total = 0
    full_total_invs_total = 0
    elim_total_muls_total = 0
    elim_total_invs_total = 0
    first_value_hex = None

    for idx in range(trials):
        a = rng.randrange(1, R)
        b = rng.randrange(1, R)
        P_pt = ec_mul(a, G)
        Q_pt = ec_mul(b, G)
        if P_pt is None or Q_pt is None or ec_mul(R, P_pt) is not None or ec_mul(R, Q_pt) is not None:
            violations += 1
        else:
            torsion_checks += 1

        ctx_full = Fp2Ctx(P)
        ctx_elim = Fp2Ctx(P)
        val_full, flm, fli, denoms = miller_tate(
            ctx_full, P_pt, Q_pt, eliminate_denom=False)
        val_elim, elm, eli, _ = miller_tate(
            ctx_elim, P_pt, Q_pt, eliminate_denom=True)
        pairs_checked += 1
        for dv in denoms:
            denom_checks += 1
            c0, c1 = dv
            if c1 == 0 and c0 % P != 0:
                denom_in_fp_nonzero += 1
                # v_T(psi(Q)) = c0 in F_p^*; final exponent (p^2-1)/r = 4(p-1)
                # kills every base-field unit.
                if pow(c0, P - 1, P) == 1 and pow(c0, exp, P) == 1:
                    denom_killed += 1
                else:
                    violations += 1
            else:
                violations += 1
        bilinear_checks += 1
        bil_ctx = Fp2Ctx(P)
        if bil_ctx.pow(base_val, (a * b) % R) == val_elim:
            bilinear_matches += 1
        else:
            violations += 1
        if val_full == val_elim:
            exact_equal += 1
        else:
            violations += 1
        if val_full != (1, 0):
            nontrivial += 1
        # Verify pairing value lies in mu_r (val^r == 1)
        chk_ctx = Fp2Ctx(P)
        if chk_ctx.pow(val_full, R) != (1, 0):
            violations += 1

        full_loop_muls_total += flm
        full_loop_invs_total += fli
        elim_loop_muls_total += elm
        elim_loop_invs_total += eli
        full_total_muls_total += ctx_full.muls
        full_total_invs_total += ctx_full.invs
        elim_total_muls_total += ctx_elim.muls
        elim_total_invs_total += ctx_elim.invs
        if idx == 0:
            first_value_hex = (val_full[0].to_bytes(3, "big").hex() + ":" +
                               val_full[1].to_bytes(3, "big").hex())

    out = {
        "task": "T-7945",
        "ok": (
            violations == 0
            and pairs_checked == trials
            and exact_equal == trials
            and torsion_checks == trials
            and nontrivial == trials
            and denom_checks > 0
            and denom_in_fp_nonzero == denom_checks
            and denom_killed == denom_checks
            and bilinear_checks == trials
            and bilinear_matches == trials
        ),
        "violations": violations,
        "curve_p": P,
        "curve_p_bits": P.bit_length(),
        "curve_a": CURVE_A,
        "curve_order_r": R,
        "curve_order_bits": R.bit_length(),
        "curve_p_plus_1_eq_4r": (P + 1 == 4 * R),
        "curve_p_mod4": P % 4,
        "generator_x": G[0],
        "generator_y": G[1],
        "distortion_map": "psi(x,y)=(-x,i*y) over Fp2=Fp[i]/(i^2+1)",
        "pairs_tested": trials,
        "torsion_checks": torsion_checks,
        "exact_equal_full_vs_eliminated": exact_equal,
        "nontrivial_pairing_values": nontrivial,
        "first_pairing_value_hex": first_value_hex,
        "denominator_checks": denom_checks,
        "denominator_in_fp_nonzero": denom_in_fp_nonzero,
        "denominator_killed_by_final_exp": denom_killed,
        "final_exp_eq_4p_minus_4": (exp == 4 * (P - 1)),
        "bilinear_checks": bilinear_checks,
        "bilinear_matches": bilinear_matches,
        "full_loop_fp2_muls_total": full_loop_muls_total,
        "full_loop_fp2_invs_total": full_loop_invs_total,
        "elim_loop_fp2_muls_total": elim_loop_muls_total,
        "elim_loop_fp2_invs_total": elim_loop_invs_total,
        "full_total_fp2_muls": full_total_muls_total,
        "full_total_fp2_invs": full_total_invs_total,
        "elim_total_fp2_muls": elim_total_muls_total,
        "elim_total_fp2_invs": elim_total_invs_total,
        "mul_savings_total": full_total_muls_total - elim_total_muls_total,
        "inv_savings_total": full_total_invs_total - elim_total_invs_total,
        "mean_full_loop_muls_per_pair": round(full_loop_muls_total / trials, 4),
        "mean_elim_loop_muls_per_pair": round(elim_loop_muls_total / trials, 4),
        "mean_full_loop_invs_per_pair": round(full_loop_invs_total / trials, 4),
        "mean_elim_loop_invs_per_pair": round(elim_loop_invs_total / trials, 4),
        "named_curve_required_by_task": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7945 k=2 Tate pairing: pairs={pairs_checked} equal={exact_equal}/50 "
        f"nontrivial={nontrivial}/50 bilinear={bilinear_matches}/50 "
        f"denom_killed={denom_killed}/{denom_checks}; loop full "
        f"muls={full_loop_muls_total} invs={full_loop_invs_total} vs elim "
        f"muls={elim_loop_muls_total} invs={elim_loop_invs_total}; "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
