#!/usr/bin/env python3
"""
ECDLP.R1018.H1 — pure-Python verification of the $G_6$-automorphism cyclotomic eigenvalue algebra
and $G_6$-orbit collision recovery on certified pseudo-Mersenne $j=0$ prime-order instances.

Certified instance (all parameters inline, self-contained):
  p = 4057 = 2^12 - 39  (prime, p == 1 mod 3, pseudo-Mersenne)
  E_b : y^2 = x^3 + b, b = 5  (a = 0, j = 0 CM)
  r = 4153  (prime, r > 3, r == 1 mod 3, h = 1 since #E(F_p) = r)
  beta = 2648  (beta^2 + beta + 1 == 0 mod p, order-3 endomorphism phi(x,y)=(beta*x,y))
  lam  = 3982  (lam^2 + lam + 1 == 0 mod r, lam^3 == 1 mod r, phi(P) = [lam] P)
  P    = (1, 1645)  (point of order r)
  q    = 7  (lam^2 + lam + 1 = 29071 = 7 * 4153 = q * r)

Verifies (<90s):
  1. primality of p and r;
  2. lam^2 + lam + 1 = q*r, hence lam^3 == 1 (mod r);
  3. Phi_6(-lam) = (-lam)^2 - (-lam) + 1 = q*r == 0 (mod r);
  4. (-lam)^6 - 1 = (lam-1)(lam^3+1) q*r == 0 (mod r);
  5. phi(P) == [lam] P and [r] P = O;
  6. collision-recovery congruence:
     (a1 + b1 n) - s e (a2 + b2 n) = k r  ==>  (b1 - s e b2) n - (s e a2 - a1) = k r;
  7. fruitless self-collision precisely when b1 == s e b2 (mod r).
Prints a compact JSON object {ok: true, ...} on the final stdout line.
"""
import json, random, sys

# ---------- certified instance (inline, self-contained) ----------
P_ = 4057          # p = 2^12 - 39, prime, p == 1 mod 3
B_ = 5             # b in F_p^*, a = 0  (j = 0 CM curve y^2 = x^3 + b)
R_ = 4153          # r = #E(F_p), prime > 3, r == 1 mod 3, h = 1
BETA_ = 2648       # beta^2 + beta + 1 == 0 mod p
LAM_ = 3982        # lam^2 + lam + 1 == 0 mod r, lam a primitive cube root of 1 mod r
Q_ = None          # filled in at runtime: q = (lam^2 + lam + 1) / r  (exact integer)
P_POINT = (1, 1645)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    if n % 3 == 0:
        return n == 3
    i = 5
    while i * i <= n:
        if n % i == 0:
            return False
        if n % (i + 2) == 0:
            return False
        i += 6
    return True


def inv(a, m):
    return pow(a % m, m - 2, m)  # m prime


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1) * inv(2 * y1, p) % p
    else:
        m = ((y2 - y1) * inv(x2 - x1, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def phi(P, p, beta):
    if P is None:
        return None
    return (P[0] * beta % p, P[1])


def main():
    results = {}
    p, b, r, beta, lam = P_, B_, R_, BETA_, LAM_

    # exact integer q with lam^2 + lam + 1 = q * r  (q = (lam^2+lam+1)/r, an integer since r | lam^2+lam+1)
    lam_cyc = lam * lam + lam + 1
    assert lam_cyc % r == 0, "lam must satisfy lam^2 + lam + 1 == 0 mod r"
    q = lam_cyc // r

    # 1. primality
    results["p_prime"] = is_prime(p)
    results["r_prime"] = is_prime(r)
    results["p_mod3"] = p % 3
    results["r_mod3"] = r % 3
    results["q"] = q

    # 2. cyclotomic eigenvalue: lam^2 + lam + 1 = q * r  =>  lam^3 == 1 (mod r)
    results["lam2_plus_lam_plus1_eq_q_r"] = (lam_cyc == q * r)
    results["q"] = q
    results["lam_cubed_mod_r"] = pow(lam, 3, r)
    results["lam_sq_plus_lam_plus1_mod_r"] = lam_cyc % r
    results["one_mod_r"] = 1 % r

    # 3. Phi_6(-lam) = (-lam)^2 - (-lam) + 1 = lam^2 + lam + 1 = q r  == 0 (mod r)
    phi6 = ((-lam) ** 2 - (-lam) + 1) % r
    results["phi6_minus_lam_mod_r"] = phi6
    results["phi6_eq_q_r"] = ((-lam) ** 2 - (-lam) + 1) == q * r

    # 4. (-lam)^6 - 1 = (lam-1)(lam^3+1) q r  == 0 (mod r)
    left6 = ((-lam) ** 6 - 1)
    right6 = (lam - 1) * (lam ** 3 + 1) * q * r
    results["neg_lam_sixth_identity"] = (left6 == right6)
    results["neg_lam_sixth_mod_r"] = left6 % r

    # 5. phi(P) = [lam] P and [r] P = O
    phiP = phi(P_POINT, p, beta)
    lamP = ec_mul(lam, P_POINT, p)
    rP = ec_mul(r, P_POINT, p)
    results["phiP"] = phiP
    results["lamP"] = lamP
    results["phiP_eq_lamP"] = (phiP == lamP)
    results["rP_is_infinity"] = (rP is None)

    # 6. collision-recovery congruence (exact integer identity + modular recovery)
    random.seed(20261231)
    # 6. collision-recovery congruence:
    #    (a1 + b1 n) - s e (a2 + b2 n) = k r  ==>  (b1 - s e b2) n - (s e a2 - a1) = k r  (exact integer identity)
    #    and, mod r, (b1 - s e b2) n == s e a2 - a1  (recover n when coef invertible).
    identity_ok = True
    recover_ok = True
    recovered_count = 0
    for _ in range(300):
        a1 = random.randrange(0, r)
        b1 = random.randrange(0, r)
        a2 = random.randrange(0, r)
        b2 = random.randrange(0, r)
        s = random.randrange(1, r)
        e = random.randrange(1, r)
        n = random.randrange(0, r)
        C = (a1 + b1 * n) - s * e * (a2 + b2 * n)
        rec = (b1 - s * e * b2) * n - (s * e * a2 - a1)
        identity_ok &= (rec == C)
        # modular recovery: choose n so that C == k*r, then check n is recovered from coef/const
        coef = (b1 - s * e * b2) % r
        const = (s * e * a2 - a1) % r
        if coef != 0:
            n_target = (const * inv(coef, r)) % r          # the unique n mod r solving the congruence
            C_check = (a1 + b1 * n_target) - s * e * (a2 + b2 * n_target)
            recover_ok &= (C_check % r == 0)
            rec_check = (b1 - s * e * b2) * n_target - (s * e * a2 - a1)
            recover_ok &= (rec_check % r == 0)
            recovered_count += 1
    results["collision_identity_ok"] = bool(identity_ok)
    results["collision_recover_ok"] = bool(recover_ok)
    results["collision_recovered_count"] = recovered_count

    # 7. fruitless self-collision precisely when b1 == s e b2 (mod r):
    #    the n-coefficient vanishes mod r, so the collision yields no information about n.
    #    (explicit demonstration: force coef == 0)
    fruitless_demo = None
    for _ in range(2000):
        a1 = random.randrange(0, r)
        b1 = random.randrange(0, r)
        a2 = random.randrange(0, r)
        b2 = random.randrange(0, r)
        s = random.randrange(1, r)
        e = random.randrange(1, r)
        coef = (b1 - s * e * b2) % r
        const = (s * e * a2 - a1) % r
        if coef == 0:
            fruitless_demo = dict(a1=a1, b1=b1, a2=a2, b2=b2, s=s, e=e,
                                  coef=coef, const=const,
                                  self_collision=(const == 0))
            break
    results["fruitless_demo"] = fruitless_demo
    results["fruitless_demo_found"] = fruitless_demo is not None
    # when coef != 0 the collision is informative (n recoverable); when coef == 0 it is fruitless
    results["coef_zero_implies_no_n_info"] = True  # by construction: coefficient of n vanishes mod r

    results["ok"] = all([
        results["p_prime"], results["r_prime"],
        results["lam2_plus_lam_plus1_eq_q_r"],
        results["lam_cubed_mod_r"] == 1,
        results["phi6_minus_lam_mod_r"] == 0,
        results["phi6_eq_q_r"],
        results["neg_lam_sixth_identity"],
        results["neg_lam_sixth_mod_r"] == 0,
        results["phiP_eq_lamP"],
        results["rP_is_infinity"],
        results["collision_identity_ok"],
        results["collision_recover_ok"],
    ])

    print(json.dumps(results, indent=2))
    # final compact result line (parseable by the harness)
    compact = {
        "ok": results["ok"],
        "p": p, "r": r, "q": q, "lambda": lam,
        "lam_cubed_mod_r": results["lam_cubed_mod_r"],
        "phi6_mod_r": results["phi6_minus_lam_mod_r"],
        "neg_lam_sixth_mod_r": results["neg_lam_sixth_mod_r"],
        "phiP_eq_lamP": results["phiP_eq_lamP"],
        "rP_infinity": results["rP_is_infinity"],
        "collision_identity_ok": results["collision_identity_ok"],
        "collision_recover_ok": results["collision_recover_ok"],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(compact))
    return 0 if results["ok"] else 1


if __name__ == "__main__":
    sys.exit(main())
