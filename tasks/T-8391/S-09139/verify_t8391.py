#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8391:
Degree-3 formal-group logarithm is additive mod p^4 on E_1(Z/p^4 Z) while
linear t fails >95% of the time.

Curve E : y^2 + x*y = x^3 + 3*x + 7 (a1=1, a2=0, a3=0, a4=3, a6=7) at
p in {101, 251, 509}.  Formal parametrization near infinity uses
  t = -X/Y in p Z / p^N Z,
  w = -Z/Y satisfying w = t^3 + t*w + 3*t*w^2 + 7*w^3,
  projective point P = (-t : 1 : -w), and t = -X/Y.
The invariant differential is omega(t) = dx/(2y + x) = 1 + t + t^2 + ...
so log_E(t) = t + t^2/2 + t^3/3 (mod p^4) for t in pZ/p^4 (higher terms
O(t^4)=0 mod p^4).

For each p and 50 deterministic random pairs (t1,t2) in p(Z/p^4):
  - Hensel-lift t1,t2 to high precision p^N (N=80) and solve w by fixed point;
  - add P+Q with exact homogeneous projective Weierstrass chord-tangent
    formulas modulo p^N (no affine divisions);
  - cancel the common p-adic coordinate factor, recover t_sum mod p^4,
    and verify the result lies on the curve (to surviving precision) and in
    E_1 (t_sum divisible by p);
  - check log_E(t_sum) = log_E(t1) + log_E(t2) mod p^4;
  - check linear t_sum - t1 - t2 is nonzero mod p^4 (and vanishes mod p^2).

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Experimental only; no
general o(sqrt(r)) ECDLP or cryptographic security claim.
"""
import json
import random

PRIMES = (101, 251, 509)
PAIRS_PER_PRIME = 50
N_LIFT = 80
A1, A2, A3, A4, A6 = 1, 0, 0, 3, 7


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def vp(n, p):
    if n == 0:
        return 10 ** 9
    v = 0
    while n % p == 0:
        n //= p
        v += 1
    return v


def hensel_w(t, mod, p, N):
    w = 0
    for _ in range(N + 5):
        w_new = (pow(t, 3, mod) + t * w + 3 * t * w * w +
                 7 * pow(w, 3, mod)) % mod
        if w_new == w:
            break
        w = w_new
    fixed = (w - (pow(t, 3, mod) + t * w + 3 * t * w * w +
                  7 * pow(w, 3, mod))) % mod == 0
    return w, fixed


def on_curve_proj(X, Y, Z, mod):
    lhs = (Y * Y * Z + A1 * X * Y * Z + A3 * Y * Z * Z) % mod
    rhs = (pow(X, 3, mod) + A2 * X * X * Z + A4 * X * Z * Z +
           A6 * pow(Z, 3, mod)) % mod
    return lhs == rhs


def add_projective(P, Q, mod):
    X1, Y1, Z1 = P
    X2, Y2, Z2 = Q
    D = (X2 * Z1 - X1 * Z2) % mod
    Nn = (Y2 * Z1 - Y1 * Z2) % mod
    M = (Y1 * X2 - Y2 * X1) % mod
    Lnum = (Nn + A1 * D) % mod
    Z1Z2 = (Z1 * Z2) % mod
    xnum = (Nn * Nn * Z1Z2 + A1 * Nn * D * Z1Z2 -
            A2 * D * D * Z1Z2 - X1 * D * D * Z2 -
            X2 * D * D * Z1) % mod
    X3 = (D * xnum) % mod
    Y3 = (-Lnum * xnum - M * D * D * Z1Z2 -
          A3 * D * D * D * Z1Z2) % mod
    Z3 = (D * D * D * Z1Z2) % mod
    return (X3, Y3, Z3), D


def main():
    violations = 0
    total_pairs = 0
    log_add_ok = 0
    linear_nonzero_ok = 0
    linear_modp2_zero_ok = 0
    in_e1_ok = 0
    curve_result_ok = 0
    out = {
        "task_id": "T-8391",
        "curve": "y^2+xy=x^3+3x+7",
        "primes_tested_str": ",".join(str(p) for p in PRIMES),
        "pairs_per_prime": PAIRS_PER_PRIME,
        "lift_precision_digits": N_LIFT,
        "log_series": "t + t^2/2 + t^3/3 mod p^4",
    }
    for p in PRIMES:
        p_prime = is_prime(p)
        # Discriminant of generalized Weierstrass nonzero mod p.
        b2 = A1 * A1 + 4 * A2
        b4 = 2 * A4 + A1 * A3
        b6 = A3 * A3 + 4 * A6
        b8 = (A1 * A1 * A6 + 4 * A2 * A6 - A1 * A3 * A4 +
              A2 * A3 * A3 - A4 * A4)
        disc = (-b2 * b2 * b8 - 8 * b4 ** 3 - 27 * b6 ** 2 +
                9 * b2 * b4 * b6) % p
        if not (p_prime and disc != 0):
            violations += 1
        modN = p ** N_LIFT
        mod4 = p ** 4
        inv2 = pow(2, -1, mod4)
        inv3 = pow(3, -1, mod4)

        def logf(t):
            return (t + pow(t, 2, mod4) * inv2 +
                    pow(t, 3, mod4) * inv3) % mod4

        rng = random.Random(3910000 + p)
        p_total = 0
        p_log_ok = 0
        p_lin_nonzero = 0
        p_lin_modp2 = 0
        p_curve_ok = 0
        for idx in range(PAIRS_PER_PRIME):
            t1 = p * rng.randrange(0, p ** 3)
            t2 = p * rng.randrange(0, p ** 3)
            while t2 == t1:
                t2 = p * rng.randrange(0, p ** 3)
            # Independent high-precision Hensel lifts agreeing mod p^4.
            lift1 = t1 + p ** 4 * rng.randrange(0, p ** (N_LIFT - 4))
            lift2 = t2 + p ** 4 * rng.randrange(0, p ** (N_LIFT - 4))
            w1, ok1 = hensel_w(lift1, modN, p, N_LIFT)
            w2, ok2 = hensel_w(lift2, modN, p, N_LIFT)
            P = ((-lift1) % modN, 1, (-w1) % modN)
            Q = ((-lift2) % modN, 1, (-w2) % modN)
            if not (ok1 and ok2 and on_curve_proj(*P, modN)
                    and on_curve_proj(*Q, modN)):
                violations += 1
                continue
            R, D = add_projective(P, Q, modN)
            if D == 0:
                violations += 1
                continue
            X, Y, Z = R
            v = min(vp(X, p), vp(Y, p), vp(Z, p))
            if v >= N_LIFT:
                violations += 1
                continue
            pv = p ** v
            Xv = X // pv
            Yv = Y // pv
            Zv = Z // pv
            mod2 = p ** (N_LIFT - v)
            # Verify reduced projective result on curve to surviving precision.
            if N_LIFT - 3 * v > 0:
                mod3 = p ** (N_LIFT - 3 * v)
                if on_curve_proj(Xv % mod3, Yv % mod3, Zv % mod3, mod3):
                    p_curve_ok += 1
                    curve_result_ok += 1
                else:
                    violations += 1
            else:
                violations += 1
            if Yv % p == 0:
                violations += 1
                continue
            invY = pow(Yv, -1, mod2)
            tsum = ((-Xv * invY) % mod2) % mod4
            p_total += 1
            if tsum % p == 0:
                in_e1_ok += 1
            else:
                violations += 1
            if (logf(tsum) - logf(t1) - logf(t2)) % mod4 == 0:
                log_add_ok += 1
                p_log_ok += 1
            else:
                violations += 1
            td = (tsum - t1 - t2) % mod4
            if td != 0:
                linear_nonzero_ok += 1
                p_lin_nonzero += 1
            else:
                violations += 1
            if td % (p * p) == 0:
                linear_modp2_zero_ok += 1
                p_lin_modp2 += 1
            else:
                violations += 1
        total_pairs += p_total
        out[f"p{p}_prime"] = p_prime
        out[f"p{p}_discriminant_nonzero_mod_p"] = (disc != 0)
        out[f"p{p}_pairs_tested"] = p_total
        out[f"p{p}_log_additivity_ok"] = p_log_ok
        out[f"p{p}_linear_nonzero_ok"] = p_lin_nonzero
        out[f"p{p}_linear_vanishes_mod_p2_ok"] = p_lin_modp2
        out[f"p{p}_projective_result_curve_ok"] = p_curve_ok

    log_rate = log_add_ok / total_pairs if total_pairs else 0.0
    lin_rate = linear_nonzero_ok / total_pairs if total_pairs else 0.0
    hyp_supported = (
        total_pairs == len(PRIMES) * PAIRS_PER_PRIME
        and log_add_ok == total_pairs
        and linear_nonzero_ok > 0.95 * total_pairs
    )
    out["pairs_tested_total"] = total_pairs
    out["log_additivity_ok_total"] = log_add_ok
    out["log_additivity_rate"] = round(log_rate, 6)
    out["linear_nonzero_total"] = linear_nonzero_ok
    out["linear_nonzero_rate"] = round(lin_rate, 6)
    out["linear_vanishes_mod_p2_total"] = linear_modp2_zero_ok
    out["e1_membership_ok_total"] = in_e1_ok
    out["projective_result_curve_ok_total"] = curve_result_ok
    out["hypothesis_100pct_log_vs_gt95pct_linear_failure_supported"] = hyp_supported
    out["no_o_sqrt_r_general_ecdlp_claim"] = True
    out["violations"] = violations
    out["ok"] = (
        violations == 0
        and total_pairs == len(PRIMES) * PAIRS_PER_PRIME
        and log_add_ok == total_pairs
        and linear_nonzero_ok == total_pairs
        and linear_modp2_zero_ok == total_pairs
        and in_e1_ok == total_pairs
        and curve_result_ok == total_pairs
        and hyp_supported
    )
    print("T-8391 formal-group log degree-3 additivity mod p^4 verifier: p=101,251,509 x 50 pairs.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
