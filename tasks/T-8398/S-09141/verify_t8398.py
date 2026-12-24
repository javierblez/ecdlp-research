#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8398 (ECDLP.R404J0.H2):
libsecp256k1 5-limb 52-bit multiplication with folding constant 16*c_secp.

Uses L = 2^52, 5 limbs, top limb a4 < T = 2^48, and
p_secp = 2^256 - c_secp with c_secp = 2^32 + 977.
Because L^5 = 2^260 = 16*2^256 = 16*B and B ≡ c_secp (mod p_secp),
L^5 ≡ 16*c_secp (mod p_secp), giving the folding constant R = 16*c_secp.
For 500 deterministic 256-bit inputs a,b in [0,p):
  - converts both to 5 limbs base L (a0..a3 < L, a4 < T);
  - runs 5x5 limb convolution, folds limbs 5..8 with R, carries/folds
    excess, folds top bits above 2^256 using q*c_secp, and subtracts p
    conditionally;
  - verifies exact equality of reconstructed limbs with (a*b) mod p.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

L = 1 << 52
MASK = L - 1
T = 1 << 48
TOPMASK = T - 1
C = (1 << 32) + 977
P = (1 << 256) - C
B = 1 << 256
R = 16 * C
NUM_TESTS = 500


def to_limbs(x):
    return [(x >> (52 * i)) & MASK for i in range(5)]


def limbs_to_int(a):
    return sum(a[i] << (52 * i) for i in range(5))


def mul52(a, b):
    conv = [0] * 9
    for i in range(5):
        ai = a[i]
        for j in range(5):
            conv[i + j] += ai * b[j]
    d = conv[:5]
    for k in range(5, 9):
        d[k - 5] += conv[k] * R
    for i in range(4):
        carry, d[i] = divmod(d[i], L)
        d[i + 1] += carry
    while d[4] >= L:
        hi, d[4] = divmod(d[4], L)
        d[0] += hi * R
        for i in range(4):
            carry, d[i] = divmod(d[i], L)
            d[i + 1] += carry
    q = d[4] >> 48
    d[4] &= TOPMASK
    d[0] += q * C
    for i in range(4):
        carry, d[i] = divmod(d[i], L)
        d[i + 1] += carry
    while d[4] >> 48:
        q = d[4] >> 48
        d[4] &= TOPMASK
        d[0] += q * C
        for i in range(4):
            carry, d[i] = divmod(d[i], L)
            d[i + 1] += carry
    val = limbs_to_int(d)
    if val >= P:
        val -= P
    return to_limbs(val)


def det_mod(label, mod_val):
    h = hashlib.sha256(label.encode("ascii")).digest()
    return int.from_bytes(h, "big") % mod_val


def main():
    violations = 0
    inputs_canonical_ok = 0
    products_ok = 0
    folding_identity_ok = ((L ** 5 - R) % P == 0) and (L ** 5 == 16 * B)
    if not folding_identity_ok:
        violations += 1
    for i in range(NUM_TESTS):
        a = det_mod(f"T-8398:a:{i}", P)
        b = det_mod(f"T-8398:b:{i}", P)
        la = to_limbs(a)
        lb = to_limbs(b)
        if (all(la[j] < L for j in range(4)) and la[4] < T
                and all(lb[j] < L for j in range(4)) and lb[4] < T
                and limbs_to_int(la) == a and limbs_to_int(lb) == b):
            inputs_canonical_ok += 1
        else:
            violations += 1
        lc = mul52(la, lb)
        c_val = limbs_to_int(lc)
        if (c_val == (a * b) % P
                and all(lc[j] < L for j in range(4))
                and lc[4] < T):
            products_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8398",
        "theorem": "ECDLP.R404J0.H2",
        "modulus": "secp256k1 p = 2^256 - 2^32 - 977",
        "limb_bits": 52,
        "num_limbs": 5,
        "top_limb_bits": 48,
        "folding_constant_hex": hex(R),
        "folding_identity_L5_eq_16c_mod_p_ok": folding_identity_ok,
        "tests": NUM_TESTS,
        "inputs_canonical_5limb_ok": inputs_canonical_ok,
        "products_match_int_ok": products_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and folding_identity_ok
            and inputs_canonical_ok == NUM_TESTS
            and products_ok == NUM_TESTS
        ),
    }
    print("T-8398 5-limb 52-bit secp256k1 multiplication verifier: 500 products.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
