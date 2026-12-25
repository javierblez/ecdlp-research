#!/usr/bin/env python3
r"""Falsifiable verifier for T-8683: BLS short signatures, 5-signer aggregation,
naive same-message rogue-key forgery, and BDN key-delinearization defense on
a k = 2 supersingular j = 0 curve E_7(F_p) with exact Miller-loop reduced Tate
pairing (pure Python stdlib, deterministic).
"""

import hashlib
import json
import random
import sys
import time

# ---------------------------------------------------------------------------
# Deterministic curve parameters: supersingular j = 0 curve E_7(F_p)
# p = 60041 = 6 * 10007 - 1, p == 2 (mod 3), prime r = 10007 > 1000, k = 2
# ---------------------------------------------------------------------------
P = 60041
B = 7
R = 10007
COFACTOR = (P + 1) // R  # 6
SEED = 8683


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def tonelli_shanks(n: int, p: int):
    """Return square root r with r^2 == n (mod p), or None if non-residue."""
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    r = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tmp = (t * t) % p
        while tmp != 1:
            tmp = (tmp * tmp) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


# ---------------------------------------------------------------------------
# E_7(F_p): y^2 = x^3 + 7 arithmetic (None = point at infinity O)
# ---------------------------------------------------------------------------
def ec_on_curve(pt) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + B)) % P == 0


def ec_neg(pt):
    if pt is None:
        return None
    x, y = pt
    return (x, (-y) % P)


def ec_add(p1, p2):
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    x1, y1 = p1
    x2, y2 = p2
    if x1 == x2:
        if (y1 + y2) % P == 0:
            return None
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    return (x3, y3)


def ec_mul_unreduced(k: int, pt):
    """Exact binary double-and-add WITHOUT reducing k modulo r."""
    if k < 0:
        return ec_mul_unreduced(-k, ec_neg(pt))
    acc = None
    addend = pt
    n = k
    while n > 0:
        if n & 1:
            acc = ec_add(acc, addend)
        addend = ec_add(addend, addend)
        n >>= 1
    return acc


def ec_in_r_subgroup(pt) -> bool:
    """Verify pt is a valid point on E_7(F_p) with unreduced [r]pt = O."""
    return ec_on_curve(pt) and ec_mul_unreduced(R, pt) is None


# ---------------------------------------------------------------------------
# F_{p^2} = F_p[omega] / (omega^2 + omega + 1), represented as (a, b) = a + b*omega
# ---------------------------------------------------------------------------
FP2_ZERO = (0, 0)
FP2_ONE = (1, 0)
FP2_OMEGA = (0, 1)


def fp2_add(u, v):
    return ((u[0] + v[0]) % P, (u[1] + v[1]) % P)


def fp2_sub(u, v):
    return ((u[0] - v[0]) % P, (u[1] - v[1]) % P)


def fp2_mul(u, v):
    a1, b1 = u
    a2, b2 = v
    # (a1 + b1*w)(a2 + b2*w) = (a1*a2 - b1*b2) + (a1*b2 + b1*a2 - b1*b2)*w
    b1b2 = (b1 * b2) % P
    c0 = (a1 * a2 - b1b2) % P
    c1 = (a1 * b2 + b1 * a2 - b1b2) % P
    return (c0, c1)


def fp2_sq(u):
    a, b = u
    bb = (b * b) % P
    return ((a * a - bb) % P, (2 * a * b - bb) % P)


def fp2_inv(u):
    a, b = u
    norm = (a * a - a * b + b * b) % P
    if norm == 0:
        raise ZeroDivisionError("Zero element in F_{p^2}")
    inv_n = pow(norm, -1, P)
    # conjugate of a + b*w is (a - b) - b*w
    return (((a - b) * inv_n) % P, ((-b) * inv_n) % P)


def fp2_pow(u, e: int):
    acc = FP2_ONE
    base = u
    n = e
    while n > 0:
        if n & 1:
            acc = fp2_mul(acc, base)
        base = fp2_sq(base)
        n >>= 1
    return acc


# ---------------------------------------------------------------------------
# Distortion map psi(x, y) = (omega * x, y) and Miller-loop reduced Tate pairing
# ---------------------------------------------------------------------------
def distortion_psi(pt):
    if pt is None:
        return None
    x, y = pt
    return ((0, x % P), (y % P, 0))


def on_curve_fp2(pt2) -> bool:
    if pt2 is None:
        return True
    x, y = pt2
    lhs = fp2_sq(y)
    rhs = fp2_add(fp2_mul(fp2_sq(x), x), (B % P, 0))
    return lhs == rhs


def miller_line_eval(t_pt, q_pt, eval_pt2):
    """Evaluate chord/tangent line through t_pt, q_pt at eval_pt2 = (qx, qy) in F_{p^2}^2,
    together with the vertical line through t_pt + q_pt (returns (num, den, next_pt))."""
    qx, qy = eval_pt2
    x1, y1 = t_pt
    x2, y2 = q_pt
    if x1 == x2 and (y1 + y2) % P == 0:
        # Vertical line x - x1; sum is O
        num = fp2_sub(qx, (x1, 0))
        return num, FP2_ONE, None
    if x1 == x2 and y1 == y2:
        lam = (3 * x1 * x1 * pow((2 * y1) % P, -1, P)) % P
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % P, -1, P)) % P
    x3 = (lam * lam - x1 - x2) % P
    y3 = (lam * (x1 - x3) - y1) % P
    # l(qx, qy) = (qy - y1) - lam * (qx - x1)
    dx = fp2_sub(qx, (x1, 0))
    dy = fp2_sub(qy, (y1, 0))
    num = fp2_sub(dy, fp2_mul((lam, 0), dx))
    den = fp2_sub(qx, (x3, 0))
    return num, den, (x3, y3)


FINAL_EXP = (P * P - 1) // R


def tate_pairing_sym(p_pt, q_pt):
    """Symmetric reduced Tate pairing e_hat(P, Q) = e_r(P, psi(Q)) in mu_r subset F_{p^2}^*."""
    if p_pt is None or q_pt is None:
        return FP2_ONE
    q_psi = distortion_psi(q_pt)
    f_num = FP2_ONE
    f_den = FP2_ONE
    t_pt = p_pt
    bits = bin(R)[3:]  # bits below MSB
    for bit in bits:
        # Doubling step
        n1, d1, t_pt = miller_line_eval(t_pt, t_pt, q_psi)
        f_num = fp2_mul(fp2_sq(f_num), n1)
        f_den = fp2_mul(fp2_sq(f_den), d1)
        if bit == "1":
            n2, d2, t_pt = miller_line_eval(t_pt, p_pt, q_psi)
            f_num = fp2_mul(f_num, n2)
            f_den = fp2_mul(f_den, d2)
    assert t_pt is None, "Miller loop must terminate at O for P in E[r]"
    raw = fp2_mul(f_num, fp2_inv(f_den))
    return fp2_pow(raw, FINAL_EXP)


# ---------------------------------------------------------------------------
# Hash-to-curve H(m) in E_7(F_p)[r] \ {O} and BDN hash H_agg(L || Y_i) in F_r^*
# ---------------------------------------------------------------------------
def hash_to_curve(msg: bytes):
    """Domain-separated SHA-256 try-and-increment + cofactor clearing [6]Q."""
    ctr = 0
    while True:
        digest = hashlib.sha256(
            b"BLS-T8683-H2C-v1|" + msg + b"|" + ctr.to_bytes(4, "big")
        ).digest()
        x = int.from_bytes(digest, "big") % P
        rhs = (x * x * x + B) % P
        y = tonelli_shanks(rhs, P)
        if y is not None:
            if y & 1:
                y = (P - y) % P
            pt = ec_mul_unreduced(COFACTOR, (x, y))
            if pt is not None:
                return pt
        ctr += 1


def serialize_point(pt) -> bytes:
    if pt is None:
        return b"\x00" * 8
    return pt[0].to_bytes(4, "big") + pt[1].to_bytes(4, "big")


def bdn_weight(pk_list, pk_target) -> int:
    """BDN key-delinearization scalar t_i = H_agg(L || Y_i) in {1, ..., r - 1}."""
    h = hashlib.sha256()
    h.update(b"BLS-T8683-BDN-AGG-v1|")
    h.update(len(pk_list).to_bytes(4, "big"))
    for pk in pk_list:
        h.update(serialize_point(pk))
    h.update(b"|")
    h.update(serialize_point(pk_target))
    val = int.from_bytes(h.digest(), "big") % (R - 1)
    return val + 1


# ---------------------------------------------------------------------------
# BLS protocol primitives
# ---------------------------------------------------------------------------
def bls_keygen(rng: random.Random, g_pt):
    sk = rng.randrange(1, R)
    pk = ec_mul_unreduced(sk, g_pt)
    return sk, pk


def bls_sign(sk: int, msg: bytes):
    hm = hash_to_curve(msg)
    return ec_mul_unreduced(sk, hm)


def bls_verify(pk, msg: bytes, sig, g_pt) -> bool:
    if pk is None or sig is None:
        return False
    if not (ec_in_r_subgroup(pk) and ec_in_r_subgroup(sig)):
        return False
    hm = hash_to_curve(msg)
    return tate_pairing_sym(sig, g_pt) == tate_pairing_sym(hm, pk)


def bls_aggregate_sigs(sigs):
    acc = None
    for s in sigs:
        acc = ec_add(acc, s)
    return acc


def bls_verify_agg_distinct(pks, msgs, sig_agg, g_pt) -> bool:
    if len(pks) != len(msgs) or len(pks) == 0:
        return False
    if len(set(msgs)) != len(msgs):
        return False
    if not ec_in_r_subgroup(sig_agg):
        return False
    for pk in pks:
        if pk is None or not ec_in_r_subgroup(pk):
            return False
    lhs = tate_pairing_sym(sig_agg, g_pt)
    rhs = FP2_ONE
    for pk, m in zip(pks, msgs):
        rhs = fp2_mul(rhs, tate_pairing_sym(hash_to_curve(m), pk))
    return lhs == rhs


def bls_verify_same_msg_naive(pks, msg: bytes, sig_agg, g_pt) -> bool:
    if not ec_in_r_subgroup(sig_agg):
        return False
    pk_agg = None
    for pk in pks:
        if pk is None or not ec_in_r_subgroup(pk):
            return False
        pk_agg = ec_add(pk_agg, pk)
    return tate_pairing_sym(sig_agg, g_pt) == tate_pairing_sym(hash_to_curve(msg), pk_agg)


def bls_bdn_aggregate_pks(pks):
    apk = None
    weights = []
    for pk in pks:
        t_i = bdn_weight(pks, pk)
        weights.append(t_i)
        apk = ec_add(apk, ec_mul_unreduced(t_i, pk))
    return apk, weights


def bls_bdn_aggregate_sigs(pks, sigs):
    sig_agg = None
    for pk, s in zip(pks, sigs):
        t_i = bdn_weight(pks, pk)
        sig_agg = ec_add(sig_agg, ec_mul_unreduced(t_i, s))
    return sig_agg


def bls_verify_same_msg_bdn(pks, msg: bytes, sig_agg, g_pt) -> bool:
    if not ec_in_r_subgroup(sig_agg):
        return False
    for pk in pks:
        if pk is None or not ec_in_r_subgroup(pk):
            return False
    apk, _ = bls_bdn_aggregate_pks(pks)
    return tate_pairing_sym(sig_agg, g_pt) == tate_pairing_sym(hash_to_curve(msg), apk)


# ---------------------------------------------------------------------------
# Main verification suite
# ---------------------------------------------------------------------------
def main():
    t0 = time.perf_counter()
    rng = random.Random(SEED)
    violations = 0

    # 1. Curve, order, subgroup, and pairing certification
    p_prime = is_prime(P)
    r_prime = is_prime(R)
    p_mod3_eq2 = (P % 3 == 2)
    r_divides_p1 = ((P + 1) % R == 0)
    k_eq_2 = ((P - 1) % R != 0) and ((P * P - 1) % R == 0)

    # Exact point count #E_7(F_p) via Legendre symbol sum
    exact_order = 1  # point at infinity
    exp_leg = (P - 1) // 2
    for x in range(P):
        rhs = (x * x * x + B) % P
        if rhs == 0:
            exact_order += 1
        else:
            leg = pow(rhs, exp_leg, P)
            if leg == 1:
                exact_order += 2
    supersingular_order_ok = (exact_order == P + 1)

    # Deterministic generator G of E_7(F_p)[r]
    g_pt = None
    for x in range(1, P):
        y = tonelli_shanks((x * x * x + B) % P, P)
        if y is not None:
            cand = ec_mul_unreduced(COFACTOR, (x, y))
            if cand is not None:
                g_pt = cand
                break

    g_on_curve = ec_on_curve(g_pt)
    g_order_r_unreduced = (ec_mul_unreduced(R, g_pt) is None)
    g_order_r_minus_1 = (ec_mul_unreduced(R - 1, g_pt) == ec_neg(g_pt))

    # Certify omega^3 = 1, psi(G) on E_7(F_{p^2}), non-degeneracy, order r, bilinearity, symmetry
    omega_cube_ok = (fp2_pow(FP2_OMEGA, 3) == FP2_ONE) and (FP2_OMEGA != FP2_ONE)
    psi_g_on_curve = on_curve_fp2(distortion_psi(g_pt))
    g_pair = tate_pairing_sym(g_pt, g_pt)
    pairing_nondegenerate = (g_pair != FP2_ONE)
    pairing_order_r = (fp2_pow(g_pair, R) == FP2_ONE)

    bilinearity_trials = 20
    bilinearity_passed = 0
    symmetry_passed = 0
    for _ in range(bilinearity_trials):
        a = rng.randrange(1, R)
        b = rng.randrange(1, R)
        pa = ec_mul_unreduced(a, g_pt)
        pb = ec_mul_unreduced(b, g_pt)
        e_ab = tate_pairing_sym(pa, pb)
        e_ba = tate_pairing_sym(pb, pa)
        expected = fp2_pow(g_pair, (a * b) % R)
        if e_ab == expected:
            bilinearity_passed += 1
        if e_ab == e_ba:
            symmetry_passed += 1

    if not all([
        p_prime, r_prime, p_mod3_eq2, r_divides_p1, k_eq_2,
        supersingular_order_ok, g_on_curve, g_order_r_unreduced,
        g_order_r_minus_1, omega_cube_ok, psi_g_on_curve,
        pairing_nondegenerate, pairing_order_r,
        bilinearity_passed == bilinearity_trials,
        symmetry_passed == bilinearity_trials,
    ]):
        violations += 1

    # 2. (a) Individual BLS signatures: 30 honest + 30 forged (3 attack modes x 10)
    indiv_trials = 30
    indiv_honest_ok = 0
    indiv_forge_msg_rej = 0
    indiv_forge_sig_rej = 0
    indiv_forge_pk_rej = 0

    for i in range(indiv_trials):
        sk, pk = bls_keygen(rng, g_pt)
        msg = f"T8683-indiv-msg-{i:02d}-seed-{rng.getrandbits(32):08x}".encode("ascii")
        sig = bls_sign(sk, msg)
        if bls_verify(pk, msg, sig, g_pt):
            indiv_honest_ok += 1
        else:
            violations += 1

        # 30 forged signatures (10 each across 3 distinct tamper modes)
        mode = i % 3
        if mode == 0:
            bad_msg = msg + b"-tampered"
            if not bls_verify(pk, bad_msg, sig, g_pt):
                indiv_forge_msg_rej += 1
            else:
                violations += 1
        elif mode == 1:
            bad_sig = ec_add(sig, g_pt)
            if not bls_verify(pk, msg, bad_sig, g_pt):
                indiv_forge_sig_rej += 1
            else:
                violations += 1
        else:
            _, other_pk = bls_keygen(rng, g_pt)
            while other_pk == pk:
                _, other_pk = bls_keygen(rng, g_pt)
            if not bls_verify(other_pk, msg, sig, g_pt):
                indiv_forge_pk_rej += 1
            else:
                violations += 1

    indiv_forged_rejected = (
        indiv_forge_msg_rej + indiv_forge_sig_rej + indiv_forge_pk_rej
    )

    # 3. (b) Aggregate BLS signatures (k = 5 distinct messages): 20 honest + 20 tampered
    agg_trials = 20
    agg_signers = 5
    agg_honest_ok = 0
    agg_tamper_sig_rej = 0
    agg_tamper_msg_rej = 0
    agg_tamper_swap_rej = 0
    agg_tamper_drop_rej = 0

    for i in range(agg_trials):
        pks = []
        msgs = []
        sigs = []
        for j in range(agg_signers):
            sk_j, pk_j = bls_keygen(rng, g_pt)
            m_j = f"T8683-agg-{i:02d}-signer-{j}-{rng.getrandbits(32):08x}".encode("ascii")
            s_j = bls_sign(sk_j, m_j)
            pks.append(pk_j)
            msgs.append(m_j)
            sigs.append(s_j)
        sig_agg = bls_aggregate_sigs(sigs)
        if bls_verify_agg_distinct(pks, msgs, sig_agg, g_pt):
            agg_honest_ok += 1
        else:
            violations += 1

        # 20 tampered aggregates (5 each across 4 distinct tamper modes)
        mode = i % 4
        if mode == 0:
            bad_agg = ec_add(sig_agg, g_pt)
            if not bls_verify_agg_distinct(pks, msgs, bad_agg, g_pt):
                agg_tamper_sig_rej += 1
            else:
                violations += 1
        elif mode == 1:
            bad_msgs = list(msgs)
            bad_msgs[2] = bad_msgs[2] + b"-altered"
            if not bls_verify_agg_distinct(pks, bad_msgs, sig_agg, g_pt):
                agg_tamper_msg_rej += 1
            else:
                violations += 1
        elif mode == 2:
            bad_pks = list(pks)
            # Ensure swapped keys are distinct
            idx = 1
            while bad_pks[0] == bad_pks[idx]:
                idx += 1
            bad_pks[0], bad_pks[idx] = bad_pks[idx], bad_pks[0]
            if not bls_verify_agg_distinct(bad_pks, msgs, sig_agg, g_pt):
                agg_tamper_swap_rej += 1
            else:
                violations += 1
        else:
            bad_agg = ec_add(sig_agg, ec_neg(sigs[-1]))
            if not bls_verify_agg_distinct(pks, msgs, bad_agg, g_pt):
                agg_tamper_drop_rej += 1
            else:
                violations += 1

    agg_tampered_rejected = (
        agg_tamper_sig_rej + agg_tamper_msg_rej + agg_tamper_swap_rej + agg_tamper_drop_rej
    )

    # 4. (c) Same-message rogue-key attack & BDN delinearization mitigation
    rogue_2_trials = 20
    naive_same_honest_2_ok = 0
    naive_rogue_2_forgeries = 0
    bdn_same_honest_2_ok = 0
    bdn_rogue_2_naive_rej = 0
    bdn_rogue_2_scaled_rej = 0
    bdn_weights_distinct_2 = 0

    for i in range(rogue_2_trials):
        msg = f"T8683-same-msg-2p-{i:02d}-{rng.getrandbits(32):08x}".encode("ascii")
        # Victim signer 1
        sk1, pk1 = bls_keygen(rng, g_pt)
        # Honest signer 2 for honest same-message baseline
        sk2_h, pk2_h = bls_keygen(rng, g_pt)
        while pk2_h == pk1:
            sk2_h, pk2_h = bls_keygen(rng, g_pt)
        s1 = bls_sign(sk1, msg)
        s2_h = bls_sign(sk2_h, msg)
        if bls_verify_same_msg_naive([pk1, pk2_h], msg, ec_add(s1, s2_h), g_pt):
            naive_same_honest_2_ok += 1
        else:
            violations += 1
        sig_bdn_h = bls_bdn_aggregate_sigs([pk1, pk2_h], [s1, s2_h])
        if bls_verify_same_msg_bdn([pk1, pk2_h], msg, sig_bdn_h, g_pt):
            bdn_same_honest_2_ok += 1
        else:
            violations += 1

        # Rogue attacker ONLY knows pk1 (never accesses sk1):
        # Chooses x2 in [1, r-1], registers rogue pk2 = [x2]G - pk1 (ensuring pk2 != O)
        x2 = rng.randrange(1, R)
        pk2_rogue = ec_add(ec_mul_unreduced(x2, g_pt), ec_neg(pk1))
        while pk2_rogue is None or pk2_rogue == pk1:
            x2 = rng.randrange(1, R)
            pk2_rogue = ec_add(ec_mul_unreduced(x2, g_pt), ec_neg(pk1))

        # Forged signature using ONLY x2 (no sk1): sigma_forge = [x2] H(m)
        hm = hash_to_curve(msg)
        sig_forge = ec_mul_unreduced(x2, hm)

        # Under naive same-message verification, forgery succeeds 100%
        if bls_verify_same_msg_naive([pk1, pk2_rogue], msg, sig_forge, g_pt):
            naive_rogue_2_forgeries += 1
        else:
            violations += 1

        # Under BDN delinearization, weights t1 != t2 prevent pk1 cancellation
        pks_rogue = [pk1, pk2_rogue]
        _, weights = bls_bdn_aggregate_pks(pks_rogue)
        if weights[0] != weights[1]:
            bdn_weights_distinct_2 += 1
        else:
            violations += 1

        if not bls_verify_same_msg_bdn(pks_rogue, msg, sig_forge, g_pt):
            bdn_rogue_2_naive_rej += 1
        else:
            violations += 1

        # Also test scaled rogue attempt [t2 * x2] H(m)
        sig_forge_scaled = ec_mul_unreduced((weights[1] * x2) % R, hm)
        if not bls_verify_same_msg_bdn(pks_rogue, msg, sig_forge_scaled, g_pt):
            bdn_rogue_2_scaled_rej += 1
        else:
            violations += 1

    # 5-signer same-message rogue-key attack & BDN defense (10 trials)
    rogue_5_trials = 10
    naive_rogue_5_forgeries = 0
    bdn_same_honest_5_ok = 0
    bdn_rogue_5_rej = 0

    for i in range(rogue_5_trials):
        msg = f"T8683-same-msg-5p-{i:02d}-{rng.getrandbits(32):08x}".encode("ascii")
        victims_sk = []
        victims_pk = []
        for _ in range(4):
            sk_v, pk_v = bls_keygen(rng, g_pt)
            victims_sk.append(sk_v)
            victims_pk.append(pk_v)
        # Honest 5th signer baseline under BDN
        sk5_h, pk5_h = bls_keygen(rng, g_pt)
        pks_5h = victims_pk + [pk5_h]
        sigs_5h = [bls_sign(sk, msg) for sk in victims_sk + [sk5_h]]
        sig_5h_bdn = bls_bdn_aggregate_sigs(pks_5h, sigs_5h)
        if bls_verify_same_msg_bdn(pks_5h, msg, sig_5h_bdn, g_pt):
            bdn_same_honest_5_ok += 1
        else:
            violations += 1

        # Rogue 5th signer cancels sum of all 4 victim keys: Y_5 = [x5]G - sum_{j=1}^4 Y_j
        sum_victims = None
        for pk_v in victims_pk:
            sum_victims = ec_add(sum_victims, pk_v)
        x5 = rng.randrange(1, R)
        pk5_rogue = ec_add(ec_mul_unreduced(x5, g_pt), ec_neg(sum_victims))
        while pk5_rogue is None:
            x5 = rng.randrange(1, R)
            pk5_rogue = ec_add(ec_mul_unreduced(x5, g_pt), ec_neg(sum_victims))
        pks_5r = victims_pk + [pk5_rogue]
        hm = hash_to_curve(msg)
        sig_5_forge = ec_mul_unreduced(x5, hm)
        if bls_verify_same_msg_naive(pks_5r, msg, sig_5_forge, g_pt):
            naive_rogue_5_forgeries += 1
        else:
            violations += 1
        _, w5 = bls_bdn_aggregate_pks(pks_5r)
        sig_5_scaled = ec_mul_unreduced((w5[4] * x5) % R, hm)
        if (not bls_verify_same_msg_bdn(pks_5r, msg, sig_5_forge, g_pt)) and (
            not bls_verify_same_msg_bdn(pks_5r, msg, sig_5_scaled, g_pt)
        ):
            bdn_rogue_5_rej += 1
        else:
            violations += 1

    # Adaptive rogue cancellation stress test: 200 distinct (x2, c) attempts Y_2 = [x2]G - [c]Y_1
    adaptive_attempts = 200
    adaptive_cancellations = 0
    _, pk_victim_fix = bls_keygen(rng, g_pt)
    for _ in range(adaptive_attempts):
        x_try = rng.randrange(1, R)
        c_try = rng.randrange(1, R)
        pk_rog = ec_add(
            ec_mul_unreduced(x_try, g_pt),
            ec_neg(ec_mul_unreduced(c_try, pk_victim_fix)),
        )
        if pk_rog is None:
            continue
        pks_try = [pk_victim_fix, pk_rog]
        t1 = bdn_weight(pks_try, pk_victim_fix)
        t2 = bdn_weight(pks_try, pk_rog)
        # Coefficient of pk_victim_fix in apk = (t1 - c_try * t2) mod r
        if (t1 - c_try * t2) % R == 0:
            adaptive_cancellations += 1

    elapsed = time.perf_counter() - t0
    print(f"T-8683 verification completed in {elapsed:.3f}s (violations={violations})", file=sys.stderr)

    result = {
        "seed": SEED,
        "p": P,
        "b": B,
        "r": R,
        "cofactor": COFACTOR,
        "exact_curve_order": exact_order,
        "p_is_prime": p_prime,
        "r_is_prime": r_prime,
        "p_mod_3_eq_2": p_mod3_eq2,
        "r_divides_p_plus_1": r_divides_p1,
        "embedding_degree_k_eq_2": k_eq_2,
        "supersingular_order_ok": supersingular_order_ok,
        "g_x": g_pt[0],
        "g_y": g_pt[1],
        "g_on_curve": g_on_curve,
        "g_order_r_unreduced_ok": g_order_r_unreduced,
        "g_order_r_minus_1_ok": g_order_r_minus_1,
        "omega_cube_ok": omega_cube_ok,
        "psi_g_on_curve": psi_g_on_curve,
        "pairing_nondegenerate": pairing_nondegenerate,
        "pairing_order_r": pairing_order_r,
        "bilinearity_trials": bilinearity_trials,
        "bilinearity_passed": bilinearity_passed,
        "symmetry_passed": symmetry_passed,
        "indiv_trials": indiv_trials,
        "indiv_honest_accepted": indiv_honest_ok,
        "indiv_forged_rejected": indiv_forged_rejected,
        "indiv_forge_msg_rejected": indiv_forge_msg_rej,
        "indiv_forge_sig_rejected": indiv_forge_sig_rej,
        "indiv_forge_pk_rejected": indiv_forge_pk_rej,
        "agg_trials": agg_trials,
        "agg_signers": agg_signers,
        "agg_honest_accepted": agg_honest_ok,
        "agg_tampered_rejected": agg_tampered_rejected,
        "agg_tamper_sig_rejected": agg_tamper_sig_rej,
        "agg_tamper_msg_rejected": agg_tamper_msg_rej,
        "agg_tamper_swap_rejected": agg_tamper_swap_rej,
        "agg_tamper_drop_rejected": agg_tamper_drop_rej,
        "rogue_2_trials": rogue_2_trials,
        "naive_same_honest_2_accepted": naive_same_honest_2_ok,
        "naive_rogue_2_forgeries_succeeded": naive_rogue_2_forgeries,
        "bdn_same_honest_2_accepted": bdn_same_honest_2_ok,
        "bdn_weights_distinct_2": bdn_weights_distinct_2,
        "bdn_rogue_2_naive_rejected": bdn_rogue_2_naive_rej,
        "bdn_rogue_2_scaled_rejected": bdn_rogue_2_scaled_rej,
        "rogue_5_trials": rogue_5_trials,
        "naive_rogue_5_forgeries_succeeded": naive_rogue_5_forgeries,
        "bdn_same_honest_5_accepted": bdn_same_honest_5_ok,
        "bdn_rogue_5_rejected": bdn_rogue_5_rej,
        "adaptive_rogue_attempts": adaptive_attempts,
        "adaptive_rogue_cancellations": adaptive_cancellations,
        "violations": violations,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
