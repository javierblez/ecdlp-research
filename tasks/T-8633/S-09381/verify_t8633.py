#!/usr/bin/env python3
"""Independent pure-stdlib verifier for T-8633:
Recursive Bulletproofs Inner-Product Argument (IPA) over exact secp256k1
for n in {8, 16, 32} with single-MSM verification and forgery/tamper rejection.
"""

import hashlib
import json
import random
import sys
import time

# Exact secp256k1 parameters (SEC 2 v2.0)
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G_AFF = (GX, GY)
INF_JAC = (0, 1, 0)

DIMS = (8, 16, 32)
INSTANCES_PER_DIM = 20


def on_curve(pt: tuple[int, int] | None) -> bool:
    if pt is None:
        return True
    x, y = pt
    return 0 <= x < P and 0 <= y < P and (y * y - (x * x * x + 7)) % P == 0


def point_to_bytes(pt: tuple[int, int] | None) -> bytes:
    if pt is None:
        return b"\x00" * 33
    prefix = b"\x02" if (pt[1] & 1) == 0 else b"\x03"
    return prefix + pt[0].to_bytes(32, "big")


def hash_to_curve_tai(label: bytes) -> tuple[int, int]:
    """Deterministic SHA-256 try-and-increment generator derivation on secp256k1 (cofactor=1)."""
    for ctr in range(256):
        h = hashlib.sha256(label + b":" + ctr.to_bytes(2, "big")).digest()
        x = int.from_bytes(h, "big")
        if x >= P:
            continue
        rhs = (pow(x, 3, P) + 7) % P
        y = pow(rhs, (P + 1) // 4, P)
        if (y * y) % P == rhs:
            if (y & 1) != 0:
                y = P - y
            return (x, y)
    raise RuntimeError(f"hash_to_curve_tai failed for {label!r}")


def jac_to_aff(Q: tuple[int, int, int]) -> tuple[int, int] | None:
    X, Y, Z = Q
    if Z == 0:
        return None
    zinv = pow(Z, P - 2, P)
    zinv2 = (zinv * zinv) % P
    zinv3 = (zinv2 * zinv) % P
    return ((X * zinv2) % P, (Y * zinv3) % P)


def jac_dbl(Q: tuple[int, int, int]) -> tuple[int, int, int]:
    X1, Y1, Z1 = Q
    if Z1 == 0 or Y1 == 0:
        return INF_JAC
    A = (X1 * X1) % P
    B = (Y1 * Y1) % P
    C = (B * B) % P
    t = (X1 + B) % P
    D = (2 * ((t * t - A - C) % P)) % P
    E = (3 * A) % P
    F = (E * E) % P
    X3 = (F - 2 * D) % P
    Y3 = (E * (D - X3) - 8 * C) % P
    Z3 = (2 * Y1 * Z1) % P
    return (X3, Y3, Z3)


def jac_add_mixed(Q: tuple[int, int, int], R_aff: tuple[int, int]) -> tuple[int, int, int]:
    X1, Y1, Z1 = Q
    x2, y2 = R_aff
    if Z1 == 0:
        return (x2, y2, 1)
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(Q)
        return INF_JAC
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_add(Q1: tuple[int, int, int], Q2: tuple[int, int, int]) -> tuple[int, int, int]:
    X1, Y1, Z1 = Q1
    X2, Y2, Z2 = Q2
    if Z1 == 0:
        return Q2
    if Z2 == 0:
        return Q1
    Z1Z1 = (Z1 * Z1) % P
    Z2Z2 = (Z2 * Z2) % P
    U1 = (X1 * Z2Z2) % P
    U2 = (X2 * Z1Z1) % P
    S1 = (Y1 * Z2 * Z2Z2) % P
    S2 = (Y2 * Z1 * Z1Z1) % P
    H = (U2 - U1) % P
    r = (S2 - S1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(Q1)
        return INF_JAC
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (U1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - S1 * HHH) % P
    Z3 = (Z1 * Z2 * H) % P
    return (X3, Y3, Z3)


def point_add_aff(
    p1: tuple[int, int] | None, p2: tuple[int, int] | None
) -> tuple[int, int] | None:
    if p1 is None:
        return p2
    if p2 is None:
        return p1
    return jac_to_aff(jac_add_mixed((p1[0], p1[1], 1), p2))


def point_neg(pt: tuple[int, int] | None) -> tuple[int, int] | None:
    if pt is None:
        return None
    return (pt[0], (-pt[1]) % P)


def scalar_mul_unreduced(k: int, base: tuple[int, int] | None) -> tuple[int, int] | None:
    """Unreduced binary double-and-add on secp256k1 (never reduces k mod R)."""
    assert k >= 0
    if k == 0 or base is None:
        return None
    Q = INF_JAC
    for bit in bin(k)[2:]:
        if Q[2] != 0:
            Q = jac_dbl(Q)
        if bit == "1":
            Q = jac_add_mixed(Q, base)
    return jac_to_aff(Q)


def pippenger_msm(scalars: list[int], points: list[tuple[int, int]], w: int = 4) -> tuple[int, int] | None:
    """Exact Pippenger bucket multi-scalar multiplication sum_i [s_i] P_i on secp256k1."""
    assert len(scalars) == len(points)
    mask = (1 << w) - 1
    n_buckets = (1 << w) - 1
    n_windows = (256 + w - 1) // w
    sc_mod = [s % R for s in scalars]

    total = INF_JAC
    for win in range(n_windows - 1, -1, -1):
        if total[2] != 0:
            for _ in range(w):
                total = jac_dbl(total)
        shift = win * w
        buckets = [INF_JAC] * n_buckets
        any_hit = False
        for s, pt in zip(sc_mod, points):
            d = (s >> shift) & mask
            if d != 0:
                buckets[d - 1] = jac_add_mixed(buckets[d - 1], pt)
                any_hit = True
        if not any_hit:
            continue
        running = INF_JAC
        win_sum = INF_JAC
        for b in range(n_buckets - 1, -1, -1):
            if buckets[b][2] != 0:
                running = jac_add(running, buckets[b])
            if running[2] != 0:
                win_sum = jac_add(win_sum, running)
        total = jac_add(total, win_sum)
    return jac_to_aff(total)


def shamir_two_mul_jac(
    s1: int, P1: tuple[int, int], s2: int, P2: tuple[int, int]
) -> tuple[int, int, int]:
    """Simultaneous Shamir two-point scalar multiplication [s1]P1 + [s2]P2 returning Jacobian point."""
    s1 %= R
    s2 %= R
    P12 = point_add_aff(P1, P2)
    Q = INF_JAC
    max_bits = max(s1.bit_length(), s2.bit_length())
    for bit_idx in range(max_bits - 1, -1, -1):
        if Q[2] != 0:
            Q = jac_dbl(Q)
        b1 = (s1 >> bit_idx) & 1
        b2 = (s2 >> bit_idx) & 1
        if b1 and b2:
            if P12 is not None:
                Q = jac_add_mixed(Q, P12)
        elif b1:
            Q = jac_add_mixed(Q, P1)
        elif b2:
            Q = jac_add_mixed(Q, P2)
    return Q


def batch_jac_to_aff(jac_pts: list[tuple[int, int, int]]) -> list[tuple[int, int]]:
    """Convert a list of nonzero Jacobian points to affine using ONE Montgomery batch inverse."""
    m = len(jac_pts)
    prefix = [1] * m
    prod = 1
    for i, (_, _, Z) in enumerate(jac_pts):
        assert Z != 0
        prefix[i] = prod
        prod = (prod * Z) % P
    inv_prod = pow(prod, P - 2, P)
    out: list[tuple[int, int]] = [(0, 0)] * m
    for i in range(m - 1, -1, -1):
        X, Y, Z = jac_pts[i]
        zinv = (inv_prod * prefix[i]) % P
        inv_prod = (inv_prod * Z) % P
        zinv2 = (zinv * zinv) % P
        zinv3 = (zinv2 * zinv) % P
        out[i] = ((X * zinv2) % P, (Y * zinv3) % P)
    return out


def inner_product(a: list[int], b: list[int]) -> int:
    return sum(ai * bi for ai, bi in zip(a, b)) % R


def transcript_init(n: int, P_comm: tuple[int, int]) -> bytes:
    return hashlib.sha256(b"BP_IPA_T8633_V1:" + n.to_bytes(4, "big") + point_to_bytes(P_comm)).digest()


def transcript_challenge(tr: bytes, L: tuple[int, int], R_pt: tuple[int, int]) -> tuple[bytes, int]:
    new_tr = hashlib.sha256(tr + point_to_bytes(L) + point_to_bytes(R_pt)).digest()
    x = int.from_bytes(new_tr, "big") % R
    assert x != 0
    return new_tr, x


def ipa_prove_explicit_fold(
    a_in: list[int],
    b_in: list[int],
    G_in: list[tuple[int, int]],
    H_in: list[tuple[int, int]],
    U: tuple[int, int],
    P_comm: tuple[int, int],
) -> tuple[list[tuple[int, int]], list[tuple[int, int]], int, int]:
    """Reference recursive Bulletproofs IPA prover folding G_cur and H_cur explicitly."""
    n = len(a_in)
    a = [v % R for v in a_in]
    b = [v % R for v in b_in]
    G_cur = list(G_in)
    H_cur = list(H_in)
    tr = transcript_init(n, P_comm)
    L_list: list[tuple[int, int]] = []
    R_list: list[tuple[int, int]] = []
    while len(a) > 1:
        m = len(a) // 2
        aL, aR = a[:m], a[m:]
        bL, bR = b[:m], b[m:]
        GL, GR = G_cur[:m], G_cur[m:]
        HL, HR = H_cur[:m], H_cur[m:]
        cL = inner_product(aL, bR)
        cR = inner_product(aR, bL)
        L_pt = pippenger_msm(aL + bR + [cL], GR + HL + [U], w=4)
        R_pt = pippenger_msm(aR + bL + [cR], GL + HR + [U], w=4)
        assert L_pt is not None and R_pt is not None
        L_list.append(L_pt)
        R_list.append(R_pt)
        tr, x = transcript_challenge(tr, L_pt, R_pt)
        x_inv = pow(x, R - 2, R)
        a = [(x * aL[i] + x_inv * aR[i]) % R for i in range(m)]
        b = [(x_inv * bL[i] + x * bR[i]) % R for i in range(m)]
        if m > 1:
            G_jac = [shamir_two_mul_jac(x_inv, GL[i], x, GR[i]) for i in range(m)]
            H_jac = [shamir_two_mul_jac(x, HL[i], x_inv, HR[i]) for i in range(m)]
            aff_all = batch_jac_to_aff(G_jac + H_jac)
            G_cur = aff_all[:m]
            H_cur = aff_all[m:]
        else:
            break
    return L_list, R_list, a[0], b[0]


def ipa_prove(
    a_in: list[int],
    b_in: list[int],
    G_in: list[tuple[int, int]],
    H_in: list[tuple[int, int]],
    U: tuple[int, int],
    P_comm: tuple[int, int],
) -> tuple[list[tuple[int, int]], list[tuple[int, int]], int, int]:
    """Exact recursive Bulletproofs IPA prover computing L_k, R_k via exact folded scalar
    weights over the base generators G_in, H_in (identical bit-for-bit to explicit folding)."""
    n = len(a_in)
    assert n > 0 and (n & (n - 1)) == 0
    a = [v % R for v in a_in]
    b = [v % R for v in b_in]
    # After round j, G_cur[i] = sum_{t=0}^{2^j - 1} g_w[t] * G_in[i + t * cur_len]
    # and H_cur[i] = sum_{t=0}^{2^j - 1} h_w[t] * H_in[i + t * cur_len].
    g_w = [1]
    h_w = [1]

    tr = transcript_init(n, P_comm)
    L_list: list[tuple[int, int]] = []
    R_list: list[tuple[int, int]] = []

    while len(a) > 1:
        cur_len = len(a)
        m = cur_len // 2
        aL, aR = a[:m], a[m:]
        bL, bR = b[:m], b[m:]
        cL = inner_product(aL, bR)
        cR = inner_product(aR, bL)

        # Expand <aL, G_R> + <bR, H_L> + cL*U and <aR, G_L> + <bL, H_R> + cR*U into base MSMs
        L_g_sc: list[int] = []
        L_g_pt: list[tuple[int, int]] = []
        L_h_sc: list[int] = []
        L_h_pt: list[tuple[int, int]] = []
        R_g_sc: list[int] = []
        R_g_pt: list[tuple[int, int]] = []
        R_h_sc: list[int] = []
        R_h_pt: list[tuple[int, int]] = []

        for blk, (gw, hw) in enumerate(zip(g_w, h_w)):
            off = blk * cur_len
            for i in range(m):
                L_g_sc.append((aL[i] * gw) % R)
                L_g_pt.append(G_in[off + m + i])
                L_h_sc.append((bR[i] * hw) % R)
                L_h_pt.append(H_in[off + i])

                R_g_sc.append((aR[i] * gw) % R)
                R_g_pt.append(G_in[off + i])
                R_h_sc.append((bL[i] * hw) % R)
                R_h_pt.append(H_in[off + m + i])

        L_pt = pippenger_msm(L_g_sc + L_h_sc + [cL], L_g_pt + L_h_pt + [U], w=4)
        R_pt = pippenger_msm(R_g_sc + R_h_sc + [cR], R_g_pt + R_h_pt + [U], w=4)
        assert L_pt is not None and R_pt is not None

        L_list.append(L_pt)
        R_list.append(R_pt)

        tr, x = transcript_challenge(tr, L_pt, R_pt)
        x_inv = pow(x, R - 2, R)

        a = [(x * aL[i] + x_inv * aR[i]) % R for i in range(m)]
        b = [(x_inv * bL[i] + x * bR[i]) % R for i in range(m)]

        # Update folded generator weight vectors:
        # G_new[i] = x_inv * G_cur[i] + x * G_cur[i + m]
        # H_new[i] = x * H_cur[i] + x_inv * H_cur[i + m]
        new_g_w: list[int] = []
        new_h_w: list[int] = []
        for gw, hw in zip(g_w, h_w):
            new_g_w.append((gw * x_inv) % R)
            new_g_w.append((gw * x) % R)
            new_h_w.append((hw * x) % R)
            new_h_w.append((hw * x_inv) % R)
        g_w = new_g_w
        h_w = new_h_w

    assert len(a) == 1 and len(b) == 1
    return L_list, R_list, a[0], b[0]


def ipa_verify_single_msm(
    G_in: list[tuple[int, int]],
    H_in: list[tuple[int, int]],
    U: tuple[int, int],
    P_comm: tuple[int, int],
    L_list: list[tuple[int, int]],
    R_list: list[tuple[int, int]],
    a_star: int,
    b_star: int,
) -> bool:
    """Single-MSM Bulletproofs IPA verifier checking:
    sum_i (a* s_i G_i + b* s_i^(-1) H_i) + (a* b*) U - sum_j (x_j^2 L_j + x_j^(-2) R_j) - P == O."""
    n = len(G_in)
    k = n.bit_length() - 1
    if len(H_in) != n or len(L_list) != k or len(R_list) != k:
        return False
    if not (0 <= a_star < R and 0 <= b_star < R):
        return False
    if not on_curve(P_comm):
        return False
    for pt in L_list + R_list:
        if not on_curve(pt):
            return False

    tr = transcript_init(n, P_comm)
    xs: list[int] = []
    x_invs: list[int] = []
    for L_pt, R_pt in zip(L_list, R_list):
        tr, x = transcript_challenge(tr, L_pt, R_pt)
        xs.append(x)
        x_invs.append(pow(x, R - 2, R))

    # Build s_0 .. s_{n-1} in O(n) multiplications: s[i] = prod_j x_j^{bit_{k-1-j}(i) ? +1 : -1}
    s = [1] * n
    for j in range(k):
        x = xs[j]
        xi = x_invs[j]
        bit = 1 << (k - 1 - j)
        for i in range(n):
            s[i] = (s[i] * (x if (i & bit) else xi)) % R

    # Note: s_inv[i] == s[n - 1 - i] identically!
    g_scalars = [(a_star * s[i]) % R for i in range(n)]
    h_scalars = [(b_star * s[n - 1 - i]) % R for i in range(n)]
    u_scalar = (a_star * b_star) % R
    l_scalars = [(-(x * x)) % R for x in xs]
    r_scalars = [(-(xi * xi)) % R for xi in x_invs]
    p_scalar = R - 1  # -1 mod R

    all_scalars = g_scalars + h_scalars + [u_scalar] + l_scalars + r_scalars + [p_scalar]
    all_points = list(G_in) + list(H_in) + [U] + list(L_list) + list(R_list) + [P_comm]
    check_pt = pippenger_msm(all_scalars, all_points, w=4)
    return check_pt is None


def main() -> None:
    t0 = time.perf_counter()

    # 1. Certify exact secp256k1 parameters with UNREDUCED [r]G = O & [r-1]G = -G
    assert on_curve(G_AFF)
    assert scalar_mul_unreduced(R, G_AFF) is None
    assert scalar_mul_unreduced(R - 1, G_AFF) == point_neg(G_AFF)

    # 2. Derive 32 independent G_i, 32 independent H_i, and U via SHA-256 try-and-increment
    G_vec = [hash_to_curve_tai(f"BULLETPROOFS_IPA_G_{i}".encode("ascii")) for i in range(32)]
    H_vec = [hash_to_curve_tai(f"BULLETPROOFS_IPA_H_{i}".encode("ascii")) for i in range(32)]
    U = hash_to_curve_tai(b"BULLETPROOFS_IPA_U")
    all_gens = G_vec + H_vec + [U]
    assert len(set(all_gens)) == 65
    assert all(on_curve(pt) for pt in all_gens)

    rng = random.Random(8633)
    res: dict[str, int | str] = {
        "seed": 8633,
        "curve": "secp256k1",
        "cert_unreduced_rG_is_O": 1,
        "cert_unreduced_rm1G_is_negG": 1,
        "generators_derived": 65,
        "instances_per_dim": INSTANCES_PER_DIM,
    }

    total_honest = 0
    total_forged_c = 0
    total_mutated_lr = 0

    for n in DIMS:
        k_rounds = n.bit_length() - 1
        expected_proof_pts = 2 * k_rounds
        Gn = G_vec[:n]
        Hn = H_vec[:n]

        honest_ok = 0
        proof_size_ok = 0
        forged_c_reuse_rej = 0
        forged_c_reprove_rej = 0
        mutated_lr_rej = 0

        for idx in range(INSTANCES_PER_DIM):
            a = [rng.randrange(1, R) for _ in range(n)]
            b = [rng.randrange(1, R) for _ in range(n)]
            c = inner_product(a, b)
            P_comm = pippenger_msm(a + b + [c], Gn + Hn + [U], w=4)
            assert P_comm is not None and on_curve(P_comm)

            L_list, R_list, a_star, b_star = ipa_prove(a, b, Gn, Hn, U, P_comm)
            if idx == 0:
                assert (L_list, R_list, a_star, b_star) == ipa_prove_explicit_fold(a, b, Gn, Hn, U, P_comm)
            assert len(L_list) + len(R_list) == expected_proof_pts
            proof_size_ok += 1

            # (a) Honest single-MSM verification
            assert ipa_verify_single_msm(Gn, Hn, U, P_comm, L_list, R_list, a_star, b_star)
            honest_ok += 1
            total_honest += 1

            # (b1) Forged inner-product claim c' = c + 1 -> P' = P + U
            P_forged = point_add_aff(P_comm, U)
            assert P_forged is not None and P_forged != P_comm
            assert not ipa_verify_single_msm(Gn, Hn, U, P_forged, L_list, R_list, a_star, b_star)
            forged_c_reuse_rej += 1

            # Also verify fresh prover transcript bound to P_forged rejects!
            if idx < 10:
                Lf, Rf, af, bf = ipa_prove(a, b, Gn, Hn, U, P_forged)
                assert not ipa_verify_single_msm(Gn, Hn, U, P_forged, Lf, Rf, af, bf)
                forged_c_reprove_rej += 1
            total_forged_c += 1

            # (b2) Mutated transcript point (L_k or R_k shifted by G) or mutated final scalar
            L_mut = list(L_list)
            R_mut = list(R_list)
            a_mut = a_star
            if idx % 3 == 0:
                pos = idx % k_rounds
                shifted = point_add_aff(L_mut[pos], G_AFF)
                assert shifted is not None
                L_mut[pos] = shifted
            elif idx % 3 == 1:
                pos = idx % k_rounds
                shifted = point_add_aff(R_mut[pos], G_AFF)
                assert shifted is not None
                R_mut[pos] = shifted
            else:
                a_mut = (a_star + 1) % R
            assert not ipa_verify_single_msm(Gn, Hn, U, P_comm, L_mut, R_mut, a_mut, b_star)
            mutated_lr_rej += 1
            total_mutated_lr += 1

        res[f"n{n}_rounds"] = k_rounds
        res[f"n{n}_proof_points"] = expected_proof_pts
        res[f"n{n}_proof_scalars"] = 2
        res[f"n{n}_honest_accepted"] = honest_ok
        res[f"n{n}_proof_size_exact"] = proof_size_ok
        res[f"n{n}_forged_c_reuse_rejected"] = forged_c_reuse_rej
        res[f"n{n}_forged_c_reprove_rejected"] = forged_c_reprove_rej
        res[f"n{n}_mutated_transcript_rejected"] = mutated_lr_rej

    res["total_honest_accepted"] = total_honest
    res["total_forged_c_rejected"] = total_forged_c
    res["total_mutated_transcript_rejected"] = total_mutated_lr
    res["violations"] = 0

    elapsed = time.perf_counter() - t0
    print(
        f"Verified Bulletproofs IPA on secp256k1 (n in {DIMS}): "
        f"{total_honest}/60 honest accepted, {total_forged_c}/60 forged c+1 rejected, "
        f"{total_mutated_lr}/60 mutated (L,R)/scalar rejected, 0 violations in {elapsed:.3f}s",
        file=sys.stderr,
    )
    print("ECDLP_RESULT_JSON: " + json.dumps(res, sort_keys=True))


if __name__ == "__main__":
    main()
