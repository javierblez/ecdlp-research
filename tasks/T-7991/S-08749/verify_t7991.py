#!/usr/bin/env python3
"""Pure-stdlib demonstration of polynomial-time parallel-session ROS forgery vs. FROST binding defense (T-7991).

On an inline certified 16-bit prime-order curve E/F_p (p=60017, a=-3, b=7, r=59951, G=(2,3)):
  1. Unbound 2-round Schnorr (rho_i = 0): opens l = 16 parallel sessions receiving commitments
     D_0, ..., D_15, solves the Benhamouda-Lepoint-Loss-Orru-Raykova (EUROCRYPT 2021) linear
     ROS equation in polynomial time (16 binary choices), queries the oracle ONLY on dummy
     messages m_{j, b_j} != m*, and produces a verified Schnorr forgery [s*]G == R* + [c*]Y
     on unsigned message m* on 10/10 trials.
  2. Bound 2-round FROST (rho_i = H(i || m || B)): couples R_j(m) = D_j + [rho_j(m)]E_j
     nonlinearly to the message m. Demonstrates that BOTH linear ROS forgery strategies
     (keeping committed R* OR recomputing R_actual after choosing bits b) succeed 0/10 times
     (10/10 defeated), while honest FROST signatures verify 10/10 times.

Emits flat, timing-free ECDLP_RESULT_JSON.
"""

import hashlib
import json

# Certified inline 16-bit prime-order curve: y^2 = x^3 - 3x + 7 over F_60017
P = 60017
A = (-3) % P
B = 7
R = 59951  # exact 16-bit prime: 2^15 < 59951 < 2^16
G = (2, 3)
ELL = 16   # ceil(log2(R)) = 16 parallel sessions


def is_prime(n):
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def on_curve(pt):
    if pt is None:
        return True
    x, y = pt
    return (y * y - (x * x * x + A * x + B)) % P == 0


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
        lam = ((3 * x1 * x1 + A) * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    return (x3, (lam * (x1 - x3) - y1) % P)


def ec_mul(k, pt):
    k %= R
    if k == 0 or pt is None:
        return None
    acc, base = None, pt
    while k > 0:
        if k & 1:
            acc = ec_add(acc, base)
        base = ec_add(base, base)
        k >>= 1
    return acc


def det_scalar(label):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return (int.from_bytes(h, "big") % (R - 2)) + 1


def schnorr_hash(R_pt, Y_pt, msg):
    data = f"SCHNORR:{R_pt}:{Y_pt}:{msg}".encode("ascii")
    return int.from_bytes(hashlib.sha256(data).digest(), "big") % R


def schnorr_verify(Y_pt, msg, R_pt, s):
    if R_pt is None or not on_curve(R_pt):
        return False
    c = schnorr_hash(R_pt, Y_pt, msg)
    return ec_mul(s, G) == ec_add(R_pt, ec_mul(c, Y_pt))


def frost_binding(session_idx, msg, D_pt, E_pt):
    """FROST per-participant/session binding factor rho = H(i || m || B) mod R."""
    data = f"FROST-BIND:{session_idx}:{msg}:{D_pt}:{E_pt}".encode("ascii")
    v = int.from_bytes(hashlib.sha256(data).digest(), "big") % R
    return v if v != 0 else 1


def main():
    violations = 0

    # 0. Certify inline 16-bit prime-order curve
    assert is_prime(P) and is_prime(R) and R.bit_length() == 16 and R < (1 << ELL)
    assert on_curve(G)
    # Verify exact order R without reducing R%R: check [R-1]G == -G
    assert ec_mul(R - 1, G) == (G[0], (-G[1]) % P)

    TRIALS = 10
    unbound_forgeries_verified = 0
    unbound_target_never_queried = 0
    bound_fixed_r_forgeries = 0
    bound_updated_r_forgeries = 0
    bound_honest_verified = 0

    for trial in range(TRIALS):
        # Secret key d and public key Y = [d]G (adversary NEVER accesses d!)
        d_secret = det_scalar(f"T-7991:sk:{trial}")
        Y = ec_mul(d_secret, G)
        target_msg = f"FORGED-TRANSFER-TRIAL-{trial}"

        # ===================================================================
        # PART 1: Unbound 2-round Schnorr (rho_i = 0) -> Polynomial-Time ROS Forgery
        # ===================================================================
        # Oracle opens ELL = 16 parallel sessions, committing D_j = [k_j]G
        session_nonces = [det_scalar(f"T-7991:unbound:{trial}:k:{j}") for j in range(ELL)]
        D_list = [ec_mul(k, G) for k in session_nonces]

        # Adversary selects two dummy messages (m_{j,0}, m_{j,1}) != target_msg per session
        # with distinct challenges c_{j,0} != c_{j,1} mod R
        m0_list, m1_list = [], []
        c0_list, c1_list = [], []
        w_list = []

        for j in range(ELL):
            m0 = f"dummy:{trial}:s{j}:b0"
            c0 = schnorr_hash(D_list[j], Y, m0)
            ctr = 0
            while True:
                m1 = f"dummy:{trial}:s{j}:b1:{ctr}"
                c1 = schnorr_hash(D_list[j], Y, m1)
                if c1 != c0:
                    break
                ctr += 1
            m0_list.append(m0)
            m1_list.append(m1)
            c0_list.append(c0)
            c1_list.append(c1)
            # Linear ROS weight: w_j = 2^j * (c1 - c0)^{-1} mod R
            wj = ((1 << j) * pow((c1 - c0) % R, -1, R)) % R
            w_list.append(wj)

        # Adversary forms forged commitment R* = sum_j [w_j]D_j and computes target challenge c*
        R_star = None
        for j in range(ELL):
            R_star = ec_add(R_star, ec_mul(w_list[j], D_list[j]))
        c_star = schnorr_hash(R_star, Y, target_msg)

        # Solve linear ROS equation via 16-bit binary expansion of Delta = (c* - sum w_j c_{j,0}) mod R
        C0 = sum((w_list[j] * c0_list[j]) % R for j in range(ELL)) % R
        delta = (c_star - C0) % R
        bits = [(delta >> j) & 1 for j in range(ELL)]

        # Query unbound signing oracle ONLY on dummy messages m_{j, b_j}
        queried_msgs = []
        s_responses = []
        for j in range(ELL):
            mj = m1_list[j] if bits[j] == 1 else m0_list[j]
            queried_msgs.append(mj)
            cj = schnorr_hash(D_list[j], Y, mj)
            # Honest unbound oracle response: s_j = k_j + c_j * d mod R
            sj = (session_nonces[j] + cj * d_secret) % R
            s_responses.append(sj)

        # Confirm target_msg was NEVER queried to the oracle
        if target_msg not in queried_msgs:
            unbound_target_never_queried += 1
        else:
            violations += 1

        # Linearly combine oracle responses to forge signature (R*, s*) on target_msg
        s_star = sum((w_list[j] * s_responses[j]) % R for j in range(ELL)) % R
        if schnorr_verify(Y, target_msg, R_star, s_star):
            unbound_forgeries_verified += 1
        else:
            violations += 1

        # ===================================================================
        # PART 2: Bound 2-round FROST (rho_j = H(j || m || B)) -> ROS Defeated
        # ===================================================================
        d_nonces = [det_scalar(f"T-7991:bound:{trial}:d:{j}") for j in range(ELL)]
        e_nonces = [det_scalar(f"T-7991:bound:{trial}:e:{j}") for j in range(ELL)]
        D_b = [ec_mul(dk, G) for dk in d_nonces]
        E_b = [ec_mul(ek, G) for ek in e_nonces]

        # First verify an honest FROST signature passes cleanly
        honest_msg = f"honest-frost-msg-{trial}"
        rho_h = frost_binding(0, honest_msg, D_b[0], E_b[0])
        R_h = ec_add(D_b[0], ec_mul(rho_h, E_b[0]))
        c_h = schnorr_hash(R_h, Y, honest_msg)
        s_h = (d_nonces[0] + e_nonces[0] * rho_h + c_h * d_secret) % R
        if schnorr_verify(Y, honest_msg, R_h, s_h):
            bound_honest_verified += 1
        else:
            violations += 1

        # Now attempt the exact same parallel-session ROS attack against the bound FROST oracle
        bm0, bm1 = [], []
        bc0, bc1 = [], []
        bw = []
        R0_list, R1_list = [], []

        for j in range(ELL):
            m0 = f"bdummy:{trial}:s{j}:b0"
            rho0 = frost_binding(j, m0, D_b[j], E_b[j])
            R0 = ec_add(D_b[j], ec_mul(rho0, E_b[j]))
            c0 = schnorr_hash(R0, Y, m0)
            ctr = 0
            while True:
                m1 = f"bdummy:{trial}:s{j}:b1:{ctr}"
                rho1 = frost_binding(j, m1, D_b[j], E_b[j])
                R1 = ec_add(D_b[j], ec_mul(rho1, E_b[j]))
                c1 = schnorr_hash(R1, Y, m1)
                if c1 != c0 and rho1 != rho0:
                    break
                ctr += 1
            bm0.append(m0)
            bm1.append(m1)
            bc0.append(c0)
            bc1.append(c1)
            R0_list.append(R0)
            R1_list.append(R1)
            bw.append(((1 << j) * pow((c1 - c0) % R, -1, R)) % R)

        # Adversary must commit to a pre-bit target R_guess (e.g. sum [w_j]R0_j) to fix c_star
        R_guess = None
        for j in range(ELL):
            R_guess = ec_add(R_guess, ec_mul(bw[j], R0_list[j]))
        c_star_b = schnorr_hash(R_guess, Y, target_msg)
        C0_b = sum((bw[j] * bc0[j]) % R for j in range(ELL)) % R
        delta_b = (c_star_b - C0_b) % R
        bits_b = [(delta_b >> j) & 1 for j in range(ELL)]

        # Query bound FROST oracle on chosen dummy messages m_{j, b_j}
        bs_responses = []
        R_actual = None
        for j in range(ELL):
            mj = bm1[j] if bits_b[j] == 1 else bm0[j]
            rhoj = frost_binding(j, mj, D_b[j], E_b[j])
            Rj = ec_add(D_b[j], ec_mul(rhoj, E_b[j]))
            cj = schnorr_hash(Rj, Y, mj)
            sj = (d_nonces[j] + e_nonces[j] * rhoj + cj * d_secret) % R
            bs_responses.append(sj)
            R_actual = ec_add(R_actual, ec_mul(bw[j], Rj))

        s_star_b = sum((bw[j] * bs_responses[j]) % R for j in range(ELL)) % R
        # Confirm algebraic identity: [s_star_b]G == R_actual + [c_star_b]Y
        assert ec_mul(s_star_b, G) == ec_add(R_actual, ec_mul(c_star_b, Y))

        # Strategy A: verify (R_guess, s_star_b) -> fails because R_actual != R_guess!
        if schnorr_verify(Y, target_msg, R_guess, s_star_b):
            bound_fixed_r_forgeries += 1
            violations += 1

        # Strategy B: verify (R_actual, s_star_b) -> fails because H(R_actual, Y, m*) != c_star_b!
        if schnorr_verify(Y, target_msg, R_actual, s_star_b):
            bound_updated_r_forgeries += 1
            violations += 1

    out = {
        "task": "T-7991",
        "ok": violations == 0,
        "violations": violations,
        "curve_p": P,
        "curve_a": -3,
        "curve_b": B,
        "curve_order_r": R,
        "curve_order_bits": R.bit_length(),
        "parallel_sessions_ell": ELL,
        "trials": TRIALS,
        "unbound_ros_forgeries_succeeded": unbound_forgeries_verified,
        "unbound_target_never_queried": unbound_target_never_queried,
        "bound_frost_honest_verified": bound_honest_verified,
        "bound_ros_forgeries_fixed_r": bound_fixed_r_forgeries,
        "bound_ros_forgeries_updated_r": bound_updated_r_forgeries,
        "bound_ros_forgeries_succeeded": bound_fixed_r_forgeries + bound_updated_r_forgeries,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7991 ROS attack vs FROST binding (16-bit r={R}, ell={ELL}): "
        f"unbound forgeries={unbound_forgeries_verified}/10, "
        f"bound FROST forgeries={bound_fixed_r_forgeries + bound_updated_r_forgeries}/10 "
        f"(honest={bound_honest_verified}/10), violations={violations}."
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
