#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8049 (ECDH-SelfRed.3):
1. Worst-case-to-average-case ECDLP random self-reducibility on a certified
   20-bit general prime-order curve (p=524599, a=3, b=26, r=525431, G=(2,84974)):
   - 20 adversarial/structured scalars (1, 2, 3, 4, 8, ..., 16384, r//2, r-3, r-2, r-1);
   - Re-randomize Q' = [alpha]Q + [beta]G, solve Q' blindly via 16-branch Floyd
     Pollard-rho, recover exact x = (x' - beta) * alpha^-1 mod r on 20/20;
   - Compare mean Pollard-rho steps against theoretical sqrt(pi * r / 2).
2. Gap-Diffie-Hellman (DDH-vs-CDH) separation on a 49-bit k = 2 supersingular
   curve E / F_p : y^2 = x^3 + x (p = 281474976716203 == 3 mod 4,
   #E(F_p) = p + 1 = 4 * r, prime r = 70368744179051):
   - Exact Miller-loop modified reduced Tate pairing e_hat(P, Q) = t_r(P, psi(Q))^((p^2-1)/r)
     over F_{p^2} = F_p[i]/(i^2 + 1) with distortion map psi(x, y) = (-x, i*y);
   - Certify non-degeneracy e_hat(G, G) != 1 and e_hat(G, G)^r == 1;
   - Decide 20/20 real DH tuples (accepted) and 20/20 fake DH tuples (rejected) = 40/40
     in polynomial time without solving CDH.

All parameters inline; unreduced [r]G = O and [r-1]G = -G verified on both curves.
Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import math
import time

# --- Part 1 curve: 20-bit general prime-order curve (j != 0, 1728) ---
P20 = 524599
A20 = 3
B20 = 26
R20 = 525431
G20 = (2, 84974)

# --- Part 2 curve: 49-bit k = 2 supersingular curve y^2 = x^3 + x (p == 3 mod 4) ---
PSS = 281474976716203
RSS = 70368744179051
P0_SS = (2, 171335207363529)


def ec_on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (pow(x, 3, p) + a * x + b)) % p == 0


def ec_neg(P, p):
    if P is None:
        return None
    return (P[0], (-P[1]) % p)


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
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


def ec_mul_unreduced(k, P, a, p):
    """Unreduced binary ladder (never performs k %= r)."""
    res = None
    base = P
    while k > 0:
        if k & 1:
            res = ec_add(res, base, a, p)
        base = ec_add(base, base, a, p)
        k >>= 1
    return res


def det_scalar(tag, mod):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return 1 + (h % (mod - 1))


# --- Part 1: 16-branch r-adding Floyd Pollard-rho (blind to secret x') ---

def pollard_rho_solve(G, Q, r, a, p, walk_seed):
    """Solve Q = [x']G blindly via 16-branch Teske r-adding Floyd Pollard-rho."""
    # Precompute 16 deterministic step multipliers M_j = [u_j]G + [v_j]Q
    branches = []
    for j in range(16):
        uj = det_scalar(f"rho:{walk_seed}:u:{j}", r)
        vj = det_scalar(f"rho:{walk_seed}:v:{j}", r)
        Mj = ec_add(ec_mul_unreduced(uj, G, a, p), ec_mul_unreduced(vj, Q, a, p), a, p)
        branches.append((uj, vj, Mj))

    def step(Pt, ca, cb):
        idx = 0 if Pt is None else (Pt[0] & 15)
        uj, vj, Mj = branches[idx]
        return ec_add(Pt, Mj, a, p), (ca + uj) % r, (cb + vj) % r

    total_steps = 0
    for attempt in range(8):
        a0 = det_scalar(f"rho:{walk_seed}:initA:{attempt}", r)
        b0 = det_scalar(f"rho:{walk_seed}:initB:{attempt}", r)
        X = ec_add(ec_mul_unreduced(a0, G, a, p), ec_mul_unreduced(b0, Q, a, p), a, p)
        tP, tA, tB = X, a0, b0
        hP, hA, hB = X, a0, b0
        while True:
            tP, tA, tB = step(tP, tA, tB)
            hP, hA, hB = step(hP, hA, hB)
            hP, hA, hB = step(hP, hA, hB)
            total_steps += 1
            if tP == hP:
                db = (hB - tB) % r
                if db != 0:
                    da = (tA - hA) % r
                    x_found = (da * pow(db, -1, r)) % r
                    return x_found, total_steps
                break
    return None, total_steps


# --- Part 2: Exact F_{p^2} = F_p[i]/(i^2 + 1) arithmetic & Miller-loop Tate pairing ---

def fp2_add(u, v, p):
    return ((u[0] + v[0]) % p, (u[1] + v[1]) % p)


def fp2_sub(u, v, p):
    return ((u[0] - v[0]) % p, (u[1] - v[1]) % p)


def fp2_mul(u, v, p):
    # (u0 + u1*i)(v0 + v1*i) = (u0*v0 - u1*v1) + (u0*v1 + u1*v0)*i
    return ((u[0] * v[0] - u[1] * v[1]) % p, (u[0] * v[1] + u[1] * v[0]) % p)


def fp2_sq(u, p):
    return ((u[0] * u[0] - u[1] * u[1]) % p, (2 * u[0] * u[1]) % p)


def fp2_inv(u, p):
    norm = (u[0] * u[0] + u[1] * u[1]) % p
    ni = pow(norm, -1, p)
    return ((u[0] * ni) % p, (-u[1] * ni) % p)


def fp2_pow(u, e, p):
    res = (1, 0)
    base = u
    while e > 0:
        if e & 1:
            res = fp2_mul(res, base, p)
        base = fp2_sq(base, p)
        e >>= 1
    return res


def tate_pairing_modified(P, Q, r, p):
    """Modified reduced Tate pairing e_hat(P, Q) = t_r(P, psi(Q))^((p^2 - 1) // r)
    on supersingular E / F_p : y^2 = x^3 + x (p == 3 mod 4), where psi(x, y) = (-x, i*y).
    """
    if P is None or Q is None:
        return (1, 0)
    # psi(Q) = ((-Qx) mod p, Qy * i) in E(F_{p^2})
    Qx = ((-Q[0]) % p, 0)
    Qy = (0, Q[1] % p)

    def eval_line_dbl(T):
        # Tangent at T = (xT, yT) on y^2 = x^3 + x: slope lam = (3*xT^2 + 1) / (2*yT)
        # Line: (Qy - yT) - lam * (Qx - xT)
        xT, yT = T
        lam = ((3 * xT * xT + 1) * pow((2 * yT) % p, -1, p)) % p
        # Qy - yT = (-yT, Q[1])
        # Qx - xT = (-Q[0] - xT, 0)
        re = (-yT - lam * (Qx[0] - xT)) % p
        im = Qy[1]
        return (re, im)

    def eval_line_add(T, P0):
        xT, yT = T
        xP, yP = P0
        if xT == xP:
            if (yT + yP) % p == 0:
                # Vertical line X - xT evaluated at Qx
                return ((Qx[0] - xT) % p, 0)
            return eval_line_dbl(T)
        lam = ((yP - yT) * pow((xP - xT) % p, -1, p)) % p
        re = (-yT - lam * (Qx[0] - xT)) % p
        im = Qy[1]
        return (re, im)

    def eval_vert(T):
        if T is None:
            return (1, 0)
        return ((Qx[0] - T[0]) % p, 0)

    # Miller loop for r
    f_num = (1, 0)
    f_den = (1, 0)
    T = P
    for bit in bin(r)[3:]:
        # Double step
        f_num = fp2_mul(fp2_sq(f_num, p), eval_line_dbl(T), p)
        T = ec_add(T, T, 1, p)
        f_den = fp2_mul(fp2_sq(f_den, p), eval_vert(T), p)
        if bit == "1":
            f_num = fp2_mul(f_num, eval_line_add(T, P), p)
            T = ec_add(T, P, 1, p)
            f_den = fp2_mul(f_den, eval_vert(T), p)

    assert T is None  # [r]P = O
    f = fp2_mul(f_num, fp2_inv(f_den, p), p)
    # Final exponentiation: (p^2 - 1) // r
    return fp2_pow(f, (p * p - 1) // r, p)


def main():
    t0 = time.perf_counter()
    violations = 0

    # --- Part 1: Certify 20-bit general curve & run 20 adversarial random self-red solves ---
    if not ec_on_curve(G20, A20, B20, P20):
        violations += 1
    if ec_mul_unreduced(R20, G20, A20, P20) is not None:
        violations += 1
    if ec_mul_unreduced(R20 - 1, G20, A20, P20) != ec_neg(G20, P20):
        violations += 1

    adversarial_scalars = [
        1, 2, 3, 4, 8, 16, 32, 64, 128, 256,
        512, 1024, 2048, 4096, 8192, 16384,
        R20 // 2, R20 - 3, R20 - 2, R20 - 1,
    ]
    assert len(adversarial_scalars) == 20

    selfred_solved = 0
    rho_steps_sum = 0
    for idx, x in enumerate(adversarial_scalars):
        Q = ec_mul_unreduced(x, G20, A20, P20)
        alpha = det_scalar(f"T-8049:alpha:{idx}", R20)
        beta = det_scalar(f"T-8049:beta:{idx}", R20)
        Q_rand = ec_add(
            ec_mul_unreduced(alpha, Q, A20, P20),
            ec_mul_unreduced(beta, G20, A20, P20),
            A20, P20,
        )
        x_prime, steps = pollard_rho_solve(G20, Q_rand, R20, A20, P20, f"T-8049:{idx}")
        rho_steps_sum += steps
        if x_prime is None:
            violations += 1
            continue
        x_rec = ((x_prime - beta) * pow(alpha, -1, R20)) % R20
        if x_rec == x and ec_mul_unreduced(x_rec, G20, A20, P20) == Q:
            selfred_solved += 1
        else:
            violations += 1

    expected_rho_steps = math.sqrt(math.pi * R20 / 2.0)
    mean_rho_steps = rho_steps_sum / 20.0

    # --- Part 2: Certify 49-bit k=2 supersingular curve & run 40 Tate-pairing DDH tests ---
    if PSS % 4 != 3 or (PSS + 1) != 4 * RSS:
        violations += 1
    if not ec_on_curve(P0_SS, 1, 0, PSS):
        violations += 1
    GSS = ec_mul_unreduced(4, P0_SS, 1, PSS)
    if GSS is None or not ec_on_curve(GSS, 1, 0, PSS):
        violations += 1
    if ec_mul_unreduced(RSS, GSS, 1, PSS) is not None:
        violations += 1
    if ec_mul_unreduced(RSS - 1, GSS, 1, PSS) != ec_neg(GSS, PSS):
        violations += 1

    # Verify non-degeneracy & exact order r of e_hat(GSS, GSS)
    eGG = tate_pairing_modified(GSS, GSS, RSS, PSS)
    if eGG == (1, 0) or fp2_pow(eGG, RSS, PSS) != (1, 0):
        violations += 1

    ddh_real_accepted = 0
    ddh_fake_rejected = 0
    for idx in range(20):
        a_sc = det_scalar(f"T-8049:ddh:a:{idx}", RSS)
        b_sc = det_scalar(f"T-8049:ddh:b:{idx}", RSS)
        c_fake = det_scalar(f"T-8049:ddh:cfake:{idx}", RSS)
        ab_sc = (a_sc * b_sc) % RSS
        if c_fake == ab_sc:
            c_fake = (c_fake + 1) % RSS

        A = ec_mul_unreduced(a_sc, GSS, 1, PSS)
        B = ec_mul_unreduced(b_sc, GSS, 1, PSS)
        C_real = ec_mul_unreduced(ab_sc, GSS, 1, PSS)
        C_fake = ec_mul_unreduced(c_fake, GSS, 1, PSS)

        eAB = tate_pairing_modified(A, B, RSS, PSS)
        eGC_real = tate_pairing_modified(GSS, C_real, RSS, PSS)
        eGC_fake = tate_pairing_modified(GSS, C_fake, RSS, PSS)

        # Also check explicit bilinearity eAB == eGG^(a*b)
        if eAB == eGC_real and eAB == fp2_pow(eGG, ab_sc, PSS):
            ddh_real_accepted += 1
        else:
            violations += 1
        if eAB != eGC_fake:
            ddh_fake_rejected += 1
        else:
            violations += 1

    res = {
        "curve20_order_checked_unreduced": True,
        "curve20_p": P20,
        "curve20_r": R20,
        "ddh_fake_rejected": ddh_fake_rejected,
        "ddh_fake_trials": 20,
        "ddh_real_accepted": ddh_real_accepted,
        "ddh_real_trials": 20,
        "ddh_total_correct": ddh_real_accepted + ddh_fake_rejected,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "ok": (
            violations == 0
            and selfred_solved == 20
            and ddh_real_accepted == 20
            and ddh_fake_rejected == 20
        ),
        "rho_expected_sqrt_pi_r_over_2_x100": round(expected_rho_steps * 100),
        "rho_mean_steps_x100": round(mean_rho_steps * 100),
        "rho_mean_over_expected_x100": round(mean_rho_steps * 100 / expected_rho_steps),
        "selfred_adversarial_solved": selfred_solved,
        "selfred_adversarial_trials": 20,
        "ss_k2_order_checked_unreduced": True,
        "ss_k2_p": PSS,
        "ss_k2_pairing_nondegenerate": (eGG != (1, 0)),
        "ss_k2_r": RSS,
        "task": "T-8049",
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8049 SelfRed + Gap-DDH: selfred={selfred_solved}/20 "
        f"(rho_mean={mean_rho_steps:.1f} vs sqrt(pi*r/2)={expected_rho_steps:.1f} [{mean_rho_steps/expected_rho_steps:.2f}x]), "
        f"tate_ddh_real={ddh_real_accepted}/20, tate_ddh_fake={ddh_fake_rejected}/20, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
