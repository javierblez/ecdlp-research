#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8073 (J0-Pasta-2Cycle.2):
Exact 255-bit Pallas & Vesta 2-cycle parameter, dual CM endomorphism & 2^32-FFT verifier:
1. Inline 255-bit Pallas prime p and Vesta prime q (both y^2 = x^3 + 5):
   - Verifies primality of p and q (25-base deterministic Miller-Rabin);
   - Verifies exact 2-adic FFT smoothness v_2(p - 1) = 32 and v_2(q - 1) = 32,
     explicitly constructs primitive 2^32-th roots of unity zeta_p in F_p and
     zeta_q in F_q, and runs a size-16 radix-2 NTT/INTT roundtrip in both fields;
   - Verifies trace coupling tP + tV = 2, non-anomalous separation (p != q,
     tP != 1, tV != 1), and Cornacchia norm solutions 4*p = tP^2 + 3*vP^2 and
     4*q = tV^2 + 3*vV^2 confirming vP == vV identically.
2. Verifies canonical generators G_P = (-1, 2) in E_P(F_p) and G_V = (-1, 2) in E_V(F_q)
   via genuinely unreduced binary Jacobian scalar multiplication (no k %= r):
   [q]G_P = O, [q - 1]G_P = -G_P on Pallas; [p]G_V = O, [p - 1]G_V = -G_V on Vesta.
3. Verifies dual CM endomorphisms across 20 deterministic scalars on EACH curve:
   - Pallas: phi_P(x, y) = (omega_p * x, y) == [lambda_q]P and phi_P^2(P) + phi_P(P) + P == O (20/20);
   - Vesta:  phi_V(x, y) = (omega_q * x, y) == [lambda_p]Q and phi_V^2(Q) + phi_V(Q) + Q == O (20/20);
   - Verifies lambda_q is a primitive cube root of unity in F_q and lambda_p in F_p.

Emits flat timing-free scalar ECDLP_RESULT_JSON. No o(sqrt(r)) ECDLP claim.
"""
import hashlib
import json
import math
import time

# --- Exact inline 255-bit Pasta 2-cycle primes ---
P_PALLAS = 2**254 + 45560315531419706090280762371685220353
Q_VESTA = 2**254 + 45560315531506369815346746415080538113


def is_probable_prime(n):
    if n < 2:
        return False
    small_primes = [
        2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41,
        43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97,
    ]
    for sp in small_primes:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in small_primes:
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


def v2(n):
    c = 0
    while n > 0 and (n & 1) == 0:
        n >>= 1
        c += 1
    return c


def find_primitive_2k_root(mod, k):
    """Find a primitive 2^k-th root of unity in F_mod (assuming 2^k | mod - 1)."""
    exp = (mod - 1) >> k
    for g in range(2, 100):
        z = pow(g, exp, mod)
        if pow(z, 1 << (k - 1), mod) == mod - 1 and pow(z, 1 << k, mod) == 1:
            return z
    raise RuntimeError("No primitive 2^k root found")


def ntt_naive(vec, root, mod):
    n = len(vec)
    out = []
    for j in range(n):
        acc = 0
        wj = pow(root, j, mod)
        wpow = 1
        for a in vec:
            acc = (acc + a * wpow) % mod
            wpow = (wpow * wj) % mod
        out.append(acc)
    return out


def verify_ntt_roundtrip(mod, zeta_2_32):
    """Verify size-16 radix-2 NTT/INTT roundtrip using omega_16 = zeta^(2^28)."""
    w16 = pow(zeta_2_32, 1 << 28, mod)
    if pow(w16, 8, mod) != mod - 1 or pow(w16, 16, mod) != 1:
        return False
    w16_inv = pow(w16, -1, mod)
    n_inv = pow(16, -1, mod)
    vec = [(i * 1337 + 42) % mod for i in range(16)]
    fwd = ntt_naive(vec, w16, mod)
    inv = [(x * n_inv) % mod for x in ntt_naive(fwd, w16_inv, mod)]
    return inv == vec


def ec_on_curve(Pt, mod):
    if Pt is None:
        return True
    x, y = Pt
    return (y * y - (pow(x, 3, mod) + 5)) % mod == 0


def ec_neg(Pt, mod):
    return None if Pt is None else (Pt[0], (-Pt[1]) % mod)


def ec_add(P1, P2, mod):
    if P1 is None:
        return P2
    if P2 is None:
        return P1
    x1, y1 = P1
    x2, y2 = P2
    if x1 == x2:
        if (y1 + y2) % mod == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % mod, -1, mod)) % mod
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % mod, -1, mod)) % mod
    x3 = (lam * lam - x1 - x2) % mod
    y3 = (lam * (x1 - x3) - y1) % mod
    return (x3, y3)


def jac_dbl(J, mod):
    X, Y, Z = J
    if Z == 0 or Y == 0:
        return (1, 1, 0)
    Y2 = (Y * Y) % mod
    S = (4 * X * Y2) % mod
    M = (3 * X * X) % mod
    X3 = (M * M - 2 * S) % mod
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % mod
    Z3 = (2 * Y * Z) % mod
    return (X3, Y3, Z3)


def jac_madd(J, Q, mod):
    if J is None or J[2] == 0:
        return (Q[0], Q[1], 1)
    X1, Y1, Z1 = J
    x2, y2 = Q
    Z1Z1 = (Z1 * Z1) % mod
    U2 = (x2 * Z1Z1) % mod
    S2 = (y2 * Z1 * Z1Z1) % mod
    H = (U2 - X1) % mod
    rv = (S2 - Y1) % mod
    if H == 0:
        return jac_dbl(J, mod) if rv == 0 else (1, 1, 0)
    HH = (H * H) % mod
    HHH = (H * HH) % mod
    V = (X1 * HH) % mod
    X3 = (rv * rv - HHH - 2 * V) % mod
    Y3 = (rv * (V - X3) - Y1 * HHH) % mod
    Z3 = (Z1 * H) % mod
    return (X3, Y3, Z3)


def jac_to_aff(J, mod):
    if J is None or J[2] == 0:
        return None
    X, Y, Z = J
    zi = pow(Z, -1, mod)
    z2 = (zi * zi) % mod
    return ((X * z2) % mod, (Y * z2 * zi) % mod)


def ec_mul_unreduced(k, Pt, mod):
    """Unreduced binary Jacobian ladder (never performs k %= order)."""
    if k == 0 or Pt is None:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc, mod)
        if bit == "1":
            acc = jac_madd(acc, Pt, mod)
    return jac_to_aff(acc, mod)


def det_scalar(tag, mod):
    h = int.from_bytes(hashlib.sha256(tag.encode()).digest(), "big")
    return 1 + (h % (mod - 1))


def find_cube_root_of_unity(mod):
    for g in range(2, 100):
        w = pow(g, (mod - 1) // 3, mod)
        if w != 1 and (w * w + w + 1) % mod == 0:
            return w
    raise RuntimeError("No primitive cube root found")


def find_cm_eigenvalue(G, base_mod, order_mod, omega):
    """Find lambda in F_{order_mod} (lambda^2 + lambda + 1 == 0) matching phi(G) = (omega*x, y)."""
    phi_G = ((omega * G[0]) % base_mod, G[1])
    w_ord = find_cube_root_of_unity(order_mod)
    for lam in (w_ord, (w_ord * w_ord) % order_mod):
        if ec_mul_unreduced(lam, G, base_mod) == phi_G:
            return lam
    raise RuntimeError("No CM eigenvalue matched phi(G)")


def main():
    t0 = time.perf_counter()
    violations = 0

    # --- 1. Primality, 2^32-FFT smoothness, trace sum, and shared Cornacchia v ---
    p_prime = is_probable_prime(P_PALLAS)
    q_prime = is_probable_prime(Q_VESTA)
    v2_p = v2(P_PALLAS - 1)
    v2_q = v2(Q_VESTA - 1)
    tP = P_PALLAS + 1 - Q_VESTA
    tV = Q_VESTA + 1 - P_PALLAS
    trace_sum_ok = (tP + tV == 2)
    non_anom_ok = (P_PALLAS != Q_VESTA and tP != 1 and tV != 1)

    # Cornacchia norm 4*p = tP^2 + 3*vP^2 and 4*q = tV^2 + 3*vV^2
    vP = math.isqrt((4 * P_PALLAS - tP * tP) // 3)
    vV = math.isqrt((4 * Q_VESTA - tV * tV) // 3)
    cornacchia_ok = (
        vP == vV
        and 4 * P_PALLAS == tP * tP + 3 * vP * vP
        and 4 * Q_VESTA == tV * tV + 3 * vV * vV
        and 2 * (P_PALLAS + Q_VESTA) == tP * tP - 2 * tP + 2 + 3 * vP * vP
    )
    if not (p_prime and q_prime and v2_p == 32 and v2_q == 32 and trace_sum_ok and non_anom_ok and cornacchia_ok):
        violations += 1

    # Primitive 2^32-th FFT roots of unity & live size-16 NTT roundtrip in both F_p and F_q
    zeta_p = find_primitive_2k_root(P_PALLAS, 32)
    zeta_q = find_primitive_2k_root(Q_VESTA, 32)
    ntt_p_ok = verify_ntt_roundtrip(P_PALLAS, zeta_p)
    ntt_q_ok = verify_ntt_roundtrip(Q_VESTA, zeta_q)
    if not (ntt_p_ok and ntt_q_ok):
        violations += 1

    # --- 2. Unreduced generator order verification on Pallas & Vesta ---
    GP = (P_PALLAS - 1, 2)  # (-1, 2) on y^2 = x^3 + 5 over F_p
    GV = (Q_VESTA - 1, 2)   # (-1, 2) on y^2 = x^3 + 5 over F_q
    pallas_order_ok = (
        ec_on_curve(GP, P_PALLAS)
        and ec_mul_unreduced(Q_VESTA, GP, P_PALLAS) is None
        and ec_mul_unreduced(Q_VESTA - 1, GP, P_PALLAS) == ec_neg(GP, P_PALLAS)
    )
    vesta_order_ok = (
        ec_on_curve(GV, Q_VESTA)
        and ec_mul_unreduced(P_PALLAS, GV, Q_VESTA) is None
        and ec_mul_unreduced(P_PALLAS - 1, GV, Q_VESTA) == ec_neg(GV, Q_VESTA)
    )
    if not (pallas_order_ok and vesta_order_ok):
        violations += 1

    # --- 3. Dual CM endomorphisms across 20 deterministic scalars on EACH curve ---
    omega_p = find_cube_root_of_unity(P_PALLAS)
    omega_q = find_cube_root_of_unity(Q_VESTA)
    lam_q = find_cm_eigenvalue(GP, P_PALLAS, Q_VESTA, omega_p)
    lam_p = find_cm_eigenvalue(GV, Q_VESTA, P_PALLAS, omega_q)

    # Confirm dual eigenvalue identities: lam_q^2 + lam_q + 1 == 0 mod q, lam_p^2 + lam_p + 1 == 0 mod p
    if (lam_q * lam_q + lam_q + 1) % Q_VESTA != 0 or (lam_p * lam_p + lam_p + 1) % P_PALLAS != 0:
        violations += 1

    pallas_cm_ok = 0
    vesta_cm_ok = 0
    for idx in range(20):
        # Pallas (mod p, order q)
        kp = det_scalar(f"T-8073:pallas:k:{idx}", Q_VESTA)
        Pt = ec_mul_unreduced(kp, GP, P_PALLAS)
        phi_Pt = ((omega_p * Pt[0]) % P_PALLAS, Pt[1])
        phi2_Pt = ((omega_p * phi_Pt[0]) % P_PALLAS, phi_Pt[1])
        lam_Pt = ec_mul_unreduced(lam_q, Pt, P_PALLAS)
        annih_P = ec_add(ec_add(phi2_Pt, phi_Pt, P_PALLAS), Pt, P_PALLAS)
        if phi_Pt == lam_Pt and annih_P is None and ec_on_curve(phi_Pt, P_PALLAS):
            pallas_cm_ok += 1
        else:
            violations += 1

        # Vesta (mod q, order p)
        kv = det_scalar(f"T-8073:vesta:k:{idx}", P_PALLAS)
        Qt = ec_mul_unreduced(kv, GV, Q_VESTA)
        phi_Qt = ((omega_q * Qt[0]) % Q_VESTA, Qt[1])
        phi2_Qt = ((omega_q * phi_Qt[0]) % Q_VESTA, phi_Qt[1])
        lam_Qt = ec_mul_unreduced(lam_p, Qt, Q_VESTA)
        annih_V = ec_add(ec_add(phi2_Qt, phi_Qt, Q_VESTA), Qt, Q_VESTA)
        if phi_Qt == lam_Qt and annih_V is None and ec_on_curve(phi_Qt, Q_VESTA):
            vesta_cm_ok += 1
        else:
            violations += 1

    res = {
        "cornacchia_shared_v_equal": (vP == vV),
        "cornacchia_v_hex": hex(vP),
        "fft_ntt_pallas_fp_roundtrip_ok": ntt_p_ok,
        "fft_ntt_vesta_fq_roundtrip_ok": ntt_q_ok,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "non_anomalous": non_anom_ok,
        "ok": (
            violations == 0
            and p_prime
            and q_prime
            and pallas_order_ok
            and vesta_order_ok
            and pallas_cm_ok == 20
            and vesta_cm_ok == 20
        ),
        "pallas_cm_exact": pallas_cm_ok,
        "pallas_cm_trials": 20,
        "pallas_order_q_gp_eq_o": pallas_order_ok,
        "pallas_p_bits": P_PALLAS.bit_length(),
        "pallas_p_prime": p_prime,
        "pallas_v2_p_minus_1": v2_p,
        "parameters_inline": True,
        "task": "T-8073",
        "trace_sum_eq_2": trace_sum_ok,
        "vesta_cm_exact": vesta_cm_ok,
        "vesta_cm_trials": 20,
        "vesta_order_p_gv_eq_o": vesta_order_ok,
        "vesta_q_bits": Q_VESTA.bit_length(),
        "vesta_q_prime": q_prime,
        "vesta_v2_q_minus_1": v2_q,
        "violations": violations,
    }
    elapsed = time.perf_counter() - t0
    print(f"Elapsed (diagnostic, excluded from JSON): {elapsed:.3f}s")
    print(
        f"T-8073 Pallas/Vesta: p/q prime={p_prime}/{q_prime}, v2={v2_p}/{v2_q}, tP+tV=2:{trace_sum_ok}, "
        f"vP==vV:{vP==vV}, [q]GP=O:{pallas_order_ok}, [p]GV=O:{vesta_order_ok}, "
        f"CM Pallas={pallas_cm_ok}/20, CM Vesta={vesta_cm_ok}/20, NTT={ntt_p_ok}/{ntt_q_ok}, violations={violations}"
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
