#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8105 (ECDLP.R383J0.H2):
Z[omega] Euclidean division contraction 4*N(r0, r1) <= 3*N^2 < 4*N^2 and
Z[omega] Euclidean GCD recovering alpha = a + b*omega generating (r, lam - omega)
on secp256k1 and 20 smaller j = 0 primes.

Verifies:
  1. Sharpness witness (N=2, r0=1, r1=-1) attaining 4*N(r0, r1) == 3*N^2.
  2. Z[omega] Euclidean division and GCD on secp256k1's ideal (r, lam - omega),
     checking at EVERY division step:
       - exact remainder identity alpha = q*beta + rho,
       - rounding residual bounds -N <= 2*r0 <= N, -N <= 2*r1 <= N,
       - H2 contraction 4*N(r0, r1) <= 3*N^2 and 4*N(rho) <= 3*N(beta) < 4*N(beta),
     and verifying that the recovered generator alpha = (a, b) satisfies:
       - N(a, b) == r,
       - (r, 0) and (lam, -1) are both exact Z[omega] multiples of alpha,
       - live secp256k1 endomorphism kernel [a]G + [b]phi(G) = O and unreduced [r]G = O.
  3. Z[omega] Euclidean GCD on 20 smaller j = 0 primes (20 distinct primes p = 1 mod 6
     with explicit j = 0 curves y^2 = x^3 + b over F_p of prime order r = 1 mod 6),
     running Z[omega] GCD on BOTH the prime curve orders (r, lam - omega) AND the
     field primes (p, beta - omega), verifying every division step contraction <= 3/4,
     principal ideal generation, and live [a]G + [b]phi(G) = O on all 20 curves.
"""
import json
import math

SECP_P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
SECP_R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
SECP_GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
SECP_GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
SECP_BETA = 0x7AE96A2B657C07106E64479EAC3434E99CF0497512F58995C1396C28719501EE
SECP_LAM = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72


def eis_norm(z):
    a, b = z
    return a * a - a * b + b * b


def eis_add(z1, z2):
    return (z1[0] + z2[0], z1[1] + z2[1])


def eis_sub(z1, z2):
    return (z1[0] - z2[0], z1[1] - z2[1])


def eis_mul(z1, z2):
    a, b = z1
    c, d = z2
    return (a * c - b * d, a * d + b * c - b * d)


def eis_conj(z):
    c, d = z
    return (c - d, -d)


def eis_divmod_checked(alpha, beta):
    """Exact Z[omega] Euclidean division using nearest-integer rounding q=(2m+N)//(2N).
    Returns (q, rho, step_ok, ratio_4num_den)."""
    a, b = alpha
    c, d = beta
    N = eis_norm(beta)
    assert N > 0
    m0 = a * c - a * d + b * d
    m1 = b * c - a * d
    q0 = (2 * m0 + N) // (2 * N)
    q1 = (2 * m1 + N) // (2 * N)
    r0 = m0 - q0 * N
    r1 = m1 - q1 * N
    q = (q0, q1)
    rho = eis_sub(alpha, eis_mul(q, beta))
    n_r = eis_norm((r0, r1))
    n_rho = eis_norm(rho)
    ok = (
        eis_add(eis_mul(q, beta), rho) == alpha
        and -N <= 2 * r0 <= N
        and -N <= 2 * r1 <= N
        and 4 * n_r <= 3 * N * N
        and n_r < N * N
        and n_rho * N == n_r
        and 4 * n_rho <= 3 * N
        and n_rho < N
    )
    return q, rho, ok, (n_rho, N)


def eis_divides(d, x):
    """Check if d divides x in Z[omega] exactly."""
    N = eis_norm(d)
    if N == 0:
        return x == (0, 0)
    m0, m1 = eis_mul(x, eis_conj(d))
    if m0 % N != 0 or m1 % N != 0:
        return False
    q = (m0 // N, m1 // N)
    return eis_mul(q, d) == x


def eis_gcd_checked(alpha, beta):
    """Euclidean GCD in Z[omega] verifying every division step."""
    u, v = alpha, beta
    steps = 0
    all_steps_ok = True
    max_ratio = 0.0
    while v != (0, 0):
        _, rho, ok, (n_rho, N) = eis_divmod_checked(u, v)
        steps += 1
        if not ok:
            all_steps_ok = False
        ratio = n_rho / N
        if ratio > max_ratio:
            max_ratio = ratio
        u, v = v, rho
    return u, steps, all_steps_ok, max_ratio


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    while d * d <= n:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def find_cube_root_of_unity(p: int) -> int:
    """Find nontrivial w mod p with w^2 + w + 1 == 0 (mod p) for prime p = 1 (mod 3)."""
    assert (p - 1) % 3 == 0
    exp = (p - 1) // 3
    g = 2
    while True:
        w = pow(g, exp, p)
        if w != 1 and (w * w + w + 1) % p == 0:
            return w
        g += 1


def ec_add(P, Q, p):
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


def ec_mul_unreduced(k: int, P, p):
    if k < 0:
        k = -k
        P = None if P is None else (P[0], (-P[1]) % p)
    res = None
    cur = P
    while k > 0:
        if k & 1:
            res = ec_add(res, cur, p)
        cur = ec_add(cur, cur, p)
        k >>= 1
    return res


def find_small_j0_curves(count: int):
    """Deterministically construct `count` prime-order j=0 curves y^2 = x^3 + b
    over primes p = 1 (mod 6) with prime order r = 1 (mod 6) and nontrivial
    cube-root endomorphism phi(x, y) = (beta * x mod p, y)."""
    curves = []
    p = 1009  # first prime = 1 (mod 6) above 1000
    while len(curves) < count:
        if p % 6 == 1 and is_prime(p):
            beta = find_cube_root_of_unity(p)
            # Factor p = N(u, v) via our Z[omega] GCD to get the 6 possible Frobenius traces!
            pi, _, ok, _ = eis_gcd_checked((p, 0), (beta, -1))
            if ok and eis_norm(pi) == p:
                # 6 associates of pi give the 6 traces t = Tr(u * pi) = 2*a - b
                units = [(1, 0), (-1, 0), (0, 1), (0, -1), (1, 1), (-1, -1)]
                cand_orders = sorted(
                    set(p + 1 - (2 * z[0] - z[1]) for u in units for z in [eis_mul(u, pi)])
                )
                prime_orders = [r for r in cand_orders if r % 6 == 1 and is_prime(r)]
                found_for_p = False
                for b in range(1, 30):
                    # Find a point on y^2 = x^3 + b mod p
                    pt = None
                    for x in range(1, 50):
                        rhs = (x * x * x + b) % p
                        if rhs == 0:
                            continue
                        # Since p = 1 mod 6, check Euler criterion then Tonelli-Shanks or p=3 mod 4
                        if pow(rhs, (p - 1) // 2, p) == 1:
                            # Tonelli-Shanks
                            q = p - 1
                            s = 0
                            while q % 2 == 0:
                                q //= 2
                                s += 1
                            if s == 1:
                                y = pow(rhs, (p + 1) // 4, p)
                            else:
                                z = 2
                                while pow(z, (p - 1) // 2, p) != p - 1:
                                    z += 1
                                c_ts = pow(z, q, p)
                                t_ts = pow(rhs, q, p)
                                r_ts = pow(rhs, (q + 1) // 2, p)
                                m_ts = s
                                while t_ts != 1:
                                    i_ts = 1
                                    tmp = (t_ts * t_ts) % p
                                    while tmp != 1:
                                        tmp = (tmp * tmp) % p
                                        i_ts += 1
                                    b_ts = pow(c_ts, 1 << (m_ts - i_ts - 1), p)
                                    r_ts = (r_ts * b_ts) % p
                                    c_ts = (b_ts * b_ts) % p
                                    t_ts = (t_ts * c_ts) % p
                                    m_ts = i_ts
                                y = r_ts
                            if (y * y) % p == rhs:
                                pt = (x, y)
                                break
                    if pt is None:
                        continue
                    for r in prime_orders:
                        if ec_mul_unreduced(r, pt, p) is None:
                            # Confirm exact eigenvalue lam of phi(x,y) = (beta*x, y)
                            lam1 = find_cube_root_of_unity(r)
                            lam2 = (-1 - lam1) % r
                            phi_pt = ((beta * pt[0]) % p, pt[1])
                            if ec_mul_unreduced(lam1, pt, p) == phi_pt:
                                lam = lam1
                            elif ec_mul_unreduced(lam2, pt, p) == phi_pt:
                                lam = lam2
                            else:
                                continue
                            curves.append((p, b, r, beta, lam, pt))
                            found_for_p = True
                            break
                    if found_for_p:
                        break
        p += 6
    return curves


def main():
    violations = 0

    # 1. Sharpness witness at N=2, r0=1, r1=-1
    sharp_ok = (4 * eis_norm((1, -1)) == 3 * 2 * 2)
    if not sharp_ok:
        violations += 1

    # 2. secp256k1 ideal (r, lam - omega)
    secp_alpha, secp_steps, secp_steps_ok, secp_max_ratio = eis_gcd_checked(
        (SECP_R, 0), (SECP_LAM, -1)
    )
    a_s, b_s = secp_alpha
    secp_norm_ok = (eis_norm(secp_alpha) == SECP_R)
    secp_div_r_ok = eis_divides(secp_alpha, (SECP_R, 0))
    secp_div_lam_ok = eis_divides(secp_alpha, (SECP_LAM, -1))
    # Since alpha divides (lam - omega), a + b*omega | (lam - omega) => a + b*lam == 0 (mod r)
    secp_eval_zero_ok = ((a_s + b_s * SECP_LAM) % SECP_R == 0)

    # Live secp256k1 checks
    G = (SECP_GX, SECP_GY)
    phi_G = ((SECP_BETA * G[0]) % SECP_P, G[1])
    secp_rG_O = (ec_mul_unreduced(SECP_R, G, SECP_P) is None)
    secp_rm1G_negG = (ec_mul_unreduced(SECP_R - 1, G, SECP_P) == (G[0], (-G[1]) % SECP_P))
    secp_ker_O = (
        ec_add(ec_mul_unreduced(a_s, G, SECP_P), ec_mul_unreduced(b_s, phi_G, SECP_P), SECP_P)
        is None
    )
    if not (
        secp_steps_ok
        and secp_norm_ok
        and secp_div_r_ok
        and secp_div_lam_ok
        and secp_eval_zero_ok
        and secp_rG_O
        and secp_rm1G_negG
        and secp_ker_O
    ):
        violations += 1

    # 3. 20 smaller j = 0 primes (both curve order r and field prime p!)
    curves = find_small_j0_curves(20)
    if len(curves) != 20:
        violations += 1

    small_r_ok = 0
    small_p_ok = 0
    small_kernel_ok = 0
    total_div_steps = secp_steps
    all_steps_ok = secp_steps_ok
    global_max_ratio = secp_max_ratio

    for p, b, r, beta, lam, pt in curves:
        # Ideal (r, lam - omega) for curve order r
        alpha_r, st_r, ok_r, mr_r = eis_gcd_checked((r, 0), (lam, -1))
        total_div_steps += st_r
        all_steps_ok = all_steps_ok and ok_r
        if mr_r > global_max_ratio:
            global_max_ratio = mr_r
        ar, br = alpha_r
        r_good = (
            ok_r
            and eis_norm(alpha_r) == r
            and eis_divides(alpha_r, (r, 0))
            and eis_divides(alpha_r, (lam, -1))
            and (ar + br * lam) % r == 0
        )
        if r_good:
            small_r_ok += 1
        else:
            violations += 1

        # Ideal (p, beta - omega) for field prime p
        alpha_p, st_p, ok_p, mr_p = eis_gcd_checked((p, 0), (beta, -1))
        total_div_steps += st_p
        all_steps_ok = all_steps_ok and ok_p
        if mr_p > global_max_ratio:
            global_max_ratio = mr_p
        ap, bp = alpha_p
        p_good = (
            ok_p
            and eis_norm(alpha_p) == p
            and eis_divides(alpha_p, (p, 0))
            and eis_divides(alpha_p, (beta, -1))
            and (ap + bp * beta) % p == 0
        )
        if p_good:
            small_p_ok += 1
        else:
            violations += 1

        # Live endomorphism kernel check [ar]*pt + [br]*phi(pt) == O
        phi_pt = ((beta * pt[0]) % p, pt[1])
        ker = ec_add(ec_mul_unreduced(ar, pt, p), ec_mul_unreduced(br, phi_pt, p), p)
        if ker is None and ec_mul_unreduced(r, pt, p) is None:
            small_kernel_ok += 1
        else:
            violations += 1

    out = {
        "task": "T-8105",
        "ok": violations == 0 and small_r_ok == 20 and small_p_ok == 20 and small_kernel_ok == 20,
        "violations": violations,
        "sharp_three_quarters_ok": sharp_ok,
        "secp256k1_gcd_steps": secp_steps,
        "secp256k1_all_steps_contraction_ok": secp_steps_ok,
        "secp256k1_alpha_a": str(a_s),
        "secp256k1_alpha_b": str(b_s),
        "secp256k1_norm_eq_r": secp_norm_ok,
        "secp256k1_ideal_divides_r": secp_div_r_ok,
        "secp256k1_ideal_divides_lam_minus_w": secp_div_lam_ok,
        "secp256k1_eval_zero_mod_r": secp_eval_zero_ok,
        "secp256k1_unreduced_rG_is_O": secp_rG_O,
        "secp256k1_rm1G_is_neg_G": secp_rm1G_negG,
        "secp256k1_endo_kernel_ok": secp_ker_O,
        "small_j0_primes_tested": len(curves),
        "small_j0_order_ideal_ok": small_r_ok,
        "small_j0_field_ideal_ok": small_p_ok,
        "small_j0_live_kernel_ok": small_kernel_ok,
        "total_euclidean_div_steps": total_div_steps,
        "all_steps_within_three_quarters": all_steps_ok,
        "max_observed_step_ratio": round(global_max_ratio, 6),
    }
    print("T-8105 Z[omega] Euclidean division & GCD verifier: secp256k1 + 20 j=0 primes.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
