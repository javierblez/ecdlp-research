#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-7940: n=16 Bulletproof Inner-Product
Argument (4 rounds) on secp256k1 with SHA-256 Fiat-Shamir challenges and
deterministic hash-to-curve nothing-up-my-sleeve generators.

Verifies 10 deterministic valid proofs with both recursive verification and a
collapsed single multi-scalar verification, rejects 10 tampered proofs, and
demonstrates exact Pedersen binding extraction when H = [d]G is known.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  Constant-factor protocol
arithmetic only; no o(sqrt(r)) or security proof claim.
"""
import hashlib
import json

# --- Inline secp256k1 parameters (required by T-7940) ---
P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
R = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
GX = 0x79BE667EF9DCBBAC55A06295CE870B07029BFCDB2DCE28D959F2815B16F81798
GY = 0x483ADA7726A3C4655DA4FBFC0E1108A8FD17B448A68554199C47D08FFB10D4B8
G = (GX, GY)
N_VEC = 16
N_ROUNDS = 4


# --- Jacobian curve arithmetic ---
def jac_dbl(Q):
    if Q is None:
        return None
    X, Y, Z = Q
    if Y == 0 or Z == 0:
        return None
    Y2 = (Y * Y) % P
    S = (4 * X * Y2) % P
    M = (3 * X * X) % P
    X3 = (M * M - 2 * S) % P
    Y3 = (M * (S - X3) - 8 * Y2 * Y2) % P
    Z3 = (2 * Y * Z) % P
    return (X3, Y3, Z3)


def jac_add_mixed(Q, Paff):
    if Paff is None:
        return Q
    if Q is None:
        return (Paff[0], Paff[1], 1)
    X1, Y1, Z1 = Q
    x2, y2 = Paff
    Z1Z1 = (Z1 * Z1) % P
    U2 = (x2 * Z1Z1) % P
    S2 = (y2 * Z1 * Z1Z1) % P
    H = (U2 - X1) % P
    r = (S2 - Y1) % P
    if H == 0:
        if r == 0:
            return jac_dbl(Q)
        return None
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (X1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - Y1 * HHH) % P
    Z3 = (Z1 * H) % P
    return (X3, Y3, Z3)


def jac_add(Q1, Q2):
    if Q1 is None:
        return Q2
    if Q2 is None:
        return Q1
    X1, Y1, Z1 = Q1
    X2, Y2, Z2 = Q2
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
        return None
    HH = (H * H) % P
    HHH = (H * HH) % P
    V = (U1 * HH) % P
    X3 = (r * r - HHH - 2 * V) % P
    Y3 = (r * (V - X3) - S1 * HHH) % P
    Z3 = (Z1 * Z2 * H) % P
    return (X3, Y3, Z3)


def jac_to_aff(Q):
    if Q is None:
        return None
    X, Y, Z = Q
    if Z == 0:
        return None
    invZ = pow(Z, -1, P)
    invZ2 = (invZ * invZ) % P
    invZ3 = (invZ2 * invZ) % P
    return ((X * invZ2) % P, (Y * invZ3) % P)


def jac_mul(k, Paff):
    if Paff is None:
        return None
    k %= R
    if k == 0:
        return None
    acc = None
    for bit in bin(k)[2:]:
        if acc is not None:
            acc = jac_dbl(acc)
        if bit == "1":
            acc = jac_add_mixed(acc, Paff)
    return acc


def msm(terms):
    """Multi-scalar multiplication sum_i k_i * P_i; returns affine or None."""
    acc = None
    for k, pt in terms:
        k %= R
        if k != 0 and pt is not None:
            acc = jac_add(acc, jac_mul(k, pt))
    return jac_to_aff(acc)


def point_add_aff(P1, P2):
    return jac_to_aff(jac_add(jac_mul(1, P1), jac_mul(1, P2)))


def point_neg_aff(Q):
    return None if Q is None else (Q[0], (-Q[1]) % P)


# --- Hash-to-curve deterministic nothing-up-my-sleeve generators ---
def hash_to_curve(tag: bytes):
    ctr = 0
    while True:
        h = hashlib.sha256(tag + ctr.to_bytes(4, "big")).digest()
        x = int.from_bytes(h, "big") % P
        rhs = (pow(x, 3, P) + 7) % P
        y = pow(rhs, (P + 1) // 4, P)  # P == 3 mod 4
        if (y * y) % P == rhs:
            if y & 1:
                y = P - y
            if rhs != 0:
                return (x, y)
        ctr += 1


def derive_generators():
    Gs = [hash_to_curve(b"T-7940/IPA/hash-to-curve/G/" + str(i).encode())
          for i in range(N_VEC)]
    Hs = [hash_to_curve(b"T-7940/IPA/hash-to-curve/H/" + str(i).encode())
          for i in range(N_VEC)]
    U = hash_to_curve(b"T-7940/IPA/hash-to-curve/U")
    return Gs, Hs, U


# --- Transcript / Fiat-Shamir ---
def ser_point(Q) -> bytes:
    if Q is None:
        return b"\x00"
    x, y = Q
    return bytes([2 if (y % 2 == 0) else 3]) + x.to_bytes(32, "big")


def hash_scalar(tag: bytes, data: bytes) -> int:
    h = hashlib.sha256(tag + data).digest()
    x = int.from_bytes(h, "big") % R
    return x if x != 0 else 1


def transcript_init(P_point, c: int) -> bytes:
    return (b"T-7940/IPA/v1" + ser_point(P_point) +
            c.to_bytes(32, "big") + N_VEC.to_bytes(4, "big"))


def absorb_challenge(tr: bytes, rnd: int, L, Rpt):
    tr2 = tr + ser_point(L) + ser_point(Rpt)
    mu = hash_scalar(b"T-7940/IPA/challenge",
                     tr2 + rnd.to_bytes(4, "big"))
    return tr2 + mu.to_bytes(32, "big"), mu


# --- Deterministic vector/proof generation ---
def hash_vec(prefix: bytes, idx: int, n: int, length: int):
    out = []
    for j in range(length):
        h = hashlib.sha256(prefix + idx.to_bytes(4, "big") +
                           j.to_bytes(4, "big")).digest()
        out.append(int.from_bytes(h, "big") % R)
    return out


def make_statement(idx: int, Gs, Hs):
    a = hash_vec(b"T-7940/IPA/a/", idx, N_VEC, N_VEC)
    b = hash_vec(b"T-7940/IPA/b/", idx, N_VEC, N_VEC)
    c = sum((a[i] * b[i]) % R for i in range(N_VEC)) % R
    P_point = msm([(a[i], Gs[i]) for i in range(N_VEC)] +
                  [(b[i], Hs[i]) for i in range(N_VEC)])
    return a, b, c, P_point


def prove_ipa(a, b, P_point, c, Gs, Hs, U):
    cur_a = a[:]
    cur_b = b[:]
    cur_G = Gs[:]
    cur_H = Hs[:]
    tr = transcript_init(P_point, c)
    Ls = []
    Rs = []
    mus = []
    for rnd in range(N_ROUNDS):
        n = len(cur_a)
        m = n // 2
        aL, aR = cur_a[:m], cur_a[m:]
        bL, bR = cur_b[:m], cur_b[m:]
        GL, GR = cur_G[:m], cur_G[m:]
        HL, HR = cur_H[:m], cur_H[m:]
        dot_L = sum((aL[i] * bR[i]) % R for i in range(m)) % R
        dot_R = sum((aR[i] * bL[i]) % R for i in range(m)) % R
        terms_L = []
        terms_R = []
        for i in range(m):
            terms_L.append((aL[i], GR[i]))
            terms_L.append((bR[i], HL[i]))
            terms_R.append((aR[i], GL[i]))
            terms_R.append((bL[i], HR[i]))
        terms_L.append((dot_L, U))
        terms_R.append((dot_R, U))
        L = msm(terms_L)
        Rpt = msm(terms_R)
        if L is None or Rpt is None:
            raise RuntimeError("degenerate prover L/R")
        Ls.append(L)
        Rs.append(Rpt)
        tr, mu = absorb_challenge(tr, rnd, L, Rpt)
        mus.append(mu)
        invmu = pow(mu, -1, R)
        cur_a = [(mu * aL[i] + invmu * aR[i]) % R for i in range(m)]
        cur_b = [(invmu * bL[i] + mu * bR[i]) % R for i in range(m)]
        cur_G = [msm([(invmu, GL[i]), (mu, GR[i])]) for i in range(m)]
        cur_H = [msm([(mu, HL[i]), (invmu, HR[i])]) for i in range(m)]
    return Ls, Rs, cur_a[0], cur_b[0], mus


def verify_recursive(P_point, c, Gs, Hs, U, Ls, Rs, a, b):
    if len(Ls) != N_ROUNDS or len(Rs) != N_ROUNDS:
        return False
    if any(x is None for x in Ls + Rs) or P_point is None:
        return False
    curP = P_point
    curG = Gs[:]
    curH = Hs[:]
    tr = transcript_init(P_point, c)
    for rnd in range(N_ROUNDS):
        tr, mu = absorb_challenge(tr, rnd, Ls[rnd], Rs[rnd])
        mu2 = (mu * mu) % R
        invmu = pow(mu, -1, R)
        invmu2 = (invmu * invmu) % R
        curP = msm([(1, curP), (mu2, Ls[rnd]), (invmu2, Rs[rnd])])
        m = len(curG) // 2
        curG = [msm([(invmu, curG[i]), (mu, curG[i + m])])
                for i in range(m)]
        curH = [msm([(mu, curH[i]), (invmu, curH[i + m])])
                for i in range(m)]
    if curP is None or len(curG) != 1 or len(curH) != 1:
        return False
    rhs = msm([(a, curG[0]), (b, curH[0]),
               ((a * b - c) % R, U)])
    return curP == rhs


def verify_collapsed(P_point, c, Gs, Hs, U, Ls, Rs, a, b):
    if len(Ls) != N_ROUNDS or len(Rs) != N_ROUNDS:
        return False
    if any(x is None for x in Ls + Rs) or P_point is None:
        return False
    tr = transcript_init(P_point, c)
    mus = []
    for rnd in range(N_ROUNDS):
        tr, mu = absorb_challenge(tr, rnd, Ls[rnd], Rs[rnd])
        mus.append(mu)
    wg = [1]
    wh = [1]
    for rnd in range(N_ROUNDS - 1, -1, -1):
        mu = mus[rnd]
        invmu = pow(mu, -1, R)
        wg = [(w * invmu) % R for w in wg] + [(w * mu) % R for w in wg]
        wh = [(w * mu) % R for w in wh] + [(w * invmu) % R for w in wh]
    # Single multi-scalar check:
    # P + sum(mu^2 L + mu^-2 R) - a*sum(wg_i G_i) - b*sum(wh_i H_i)
    #   - (a*b - c) U = O
    terms = [(1, P_point)]
    for rnd, mu in enumerate(mus):
        mu2 = (mu * mu) % R
        inv = pow(mu, -1, R)
        inv2 = (inv * inv) % R
        terms.append((mu2, Ls[rnd]))
        terms.append((inv2, Rs[rnd]))
    for i in range(len(Gs)):
        terms.append(((-a * wg[i]) % R, Gs[i]))
        terms.append(((-b * wh[i]) % R, Hs[i]))
    terms.append(((-(a * b - c)) % R, U))
    return msm(terms) is None


def tamper_proof(idx, P_point, c, Ls, Rs, a, b, Gs, Hs):
    """Return a deterministic tampered proof variant for tamper trial idx."""
    Ls2, Rs2 = Ls[:], Rs[:]
    a2, b2, c2 = a, b, c
    kind = ["L", "L", "R", "R", "a", "a", "b", "b", "c", "c"][idx % 10]
    if kind == "L":
         j = idx % N_ROUNDS
         cand = point_add_aff(Ls2[j], Gs[idx % N_VEC])
         if cand is None:
             cand = point_neg_aff(Ls2[j])
         Ls2[j] = cand
    elif kind == "R":
         j = idx % N_ROUNDS
         cand = point_add_aff(Rs2[j], Hs[idx % N_VEC])
         if cand is None:
             cand = point_neg_aff(Rs2[j])
         Rs2[j] = cand
    elif kind == "a":
         a2 = (a + 1) % R
    elif kind == "b":
         b2 = (b + 1) % R
    else:
         c2 = (c + 1) % R
    return kind, P_point, c2, Ls2, Rs2, a2, b2


def main():
    violations = 0
    Gs, Hs, U = derive_generators()
    all_gens = Gs + Hs + [U]
    gens_distinct = len(set(all_gens)) == 33
    gens_on_curve = all(
        (y * y - (pow(x, 3, P) + 7)) % P == 0 for (x, y) in all_gens
    )
    if not (gens_distinct and gens_on_curve):
        violations += 1

    valid_trials = 10
    valid_recursive = 0
    valid_collapsed = 0
    proof_mus_nonzero = 0
    summary_first_hex = None

    proofs = []
    for idx in range(valid_trials):
        a, b, c, P_point = make_statement(idx, Gs, Hs)
        Ls, Rs, af, bf, mus = prove_ipa(a, b, P_point, c, Gs, Hs, U)
        ok_rec = verify_recursive(P_point, c, Gs, Hs, U, Ls, Rs, af, bf)
        ok_col = verify_collapsed(P_point, c, Gs, Hs, U, Ls, Rs, af, bf)
        if ok_rec:
            valid_recursive += 1
        else:
            violations += 1
        if ok_col:
            valid_collapsed += 1
        else:
            violations += 1
        if all(mu != 0 for mu in mus):
            proof_mus_nonzero += 1
        else:
            violations += 1
        proofs.append((P_point, c, Ls, Rs, af, bf))
        if idx == 0:
            summary_first_hex = hashlib.sha256(
                b"".join(ser_point(Q) for Q in Ls + Rs) +
                af.to_bytes(32, "big") + bf.to_bytes(32, "big")
            ).hexdigest()

    # --- 10 tampered proofs, cycling modification categories ---
    tamper_kinds = ["L", "L", "R", "R", "a", "a", "b", "b", "c", "c"]
    tamper_rec_rejected = 0
    tamper_col_rejected = 0
    for idx in range(10):
        P_point, c, Ls, Rs, af, bf = proofs[idx]
        kind, Pt2, c2, Ls2, Rs2, a2, b2 = tamper_proof(
            idx, P_point, c, Ls, Rs, af, bf, Gs, Hs)
        rec_ok = verify_recursive(Pt2, c2, Gs, Hs, U, Ls2, Rs2, a2, b2)
        col_ok = verify_collapsed(Pt2, c2, Gs, Hs, U, Ls2, Rs2, a2, b2)
        if not rec_ok:
            tamper_rec_rejected += 1
        else:
            violations += 1
        if not col_ok:
            tamper_col_rejected += 1
        else:
            violations += 1

    # --- Pedersen binding extraction when H = [d]G is known (10 trials) ---
    binding_trials = 10
    binding_collisions = 0
    binding_extractions = 0
    first_d_hex = None
    for idx in range(binding_trials):
        # Deterministic nonzero known discrete log d for H = [d]G.
        h = hashlib.sha256(b"T-7940/Pedersen/d/" + idx.to_bytes(4, "big")).digest()
        d = int.from_bytes(h, "big") % (R - 1) + 1
        H_bad = msm([(d, G)])
        if H_bad is None:
            violations += 1
        # Construct two distinct openings of same commitment C.
        def scalar_from(tag):
            hh = hashlib.sha256(tag + idx.to_bytes(4, "big")).digest()
            return int.from_bytes(hh, "big") % R
        x1 = scalar_from(b"T-7940/Pedersen/x1/")
        r1 = scalar_from(b"T-7940/Pedersen/r1/")
        dr = int.from_bytes(
            hashlib.sha256(b"T-7940/Pedersen/dr/" + idx.to_bytes(4, "big")).digest(),
            "big") % (R - 1) + 1
        dx = (d * dr) % R
        x2 = (x1 - dx) % R
        r2 = (r1 + dr) % R
        C1 = msm([(x1, G), (r1, H_bad)])
        C2 = msm([(x2, G), (r2, H_bad)])
        if C1 is not None and C1 == C2:
            binding_collisions += 1
        else:
            violations += 1
        # Exact extraction: (x1-x2)*G = (r2-r1)*H = (r2-r1)*d*G
        d_rec = ((x1 - x2) % R) * pow((r2 - r1) % R, -1, R) % R
        if d_rec == d:
            binding_extractions += 1
        else:
            violations += 1
        if idx == 0:
            first_d_hex = hex(d)

    out = {
        "task": "T-7940",
        "ok": (
            violations == 0
            and gens_distinct and gens_on_curve
            and valid_recursive == 10
            and valid_collapsed == 10
            and tamper_rec_rejected == 10
            and tamper_col_rejected == 10
            and binding_collisions == 10
            and binding_extractions == 10
        ),
        "violations": violations,
        "secp256k1_parameters_inline": True,
        "named_curve_required_by_task": True,
        "hash_to_curve_method": "sha256_try_and_increment",
        "generators_derived": len(all_gens),
        "generators_distinct": gens_distinct,
        "generators_on_curve": gens_on_curve,
        "n_vector": N_VEC,
        "n_rounds": N_ROUNDS,
        "valid_trials": valid_trials,
        "valid_recursive_accepted": valid_recursive,
        "valid_collapsed_accepted": valid_collapsed,
        "valid_mus_nonzero": proof_mus_nonzero,
        "tamper_trials": 10,
        "tamper_categories": "L,L,R,R,a,a,b,b,c,c",
        "tamper_recursive_rejected": tamper_rec_rejected,
        "tamper_collapsed_rejected": tamper_col_rejected,
        "pedersen_binding_trials": binding_trials,
        "pedersen_binding_collisions": binding_collisions,
        "pedersen_d_extractions": binding_extractions,
        "pedersen_first_d_hex": first_d_hex,
        "pedersen_H_eq_dG": True,
        "first_proof_digest_sha256": summary_first_hex,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7940 Bulletproof IPA n=16 secp256k1: valid rec={valid_recursive}/10 "
        f"col={valid_collapsed}/10; tamper rec_rej={tamper_rec_rejected}/10 "
        f"col_rej={tamper_col_rejected}/10; pedersen={binding_extractions}/10 "
        f"violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
