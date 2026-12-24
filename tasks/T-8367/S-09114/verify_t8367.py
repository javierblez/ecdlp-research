#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-8367 (ECDLP.R403J0.H1):
BLS12 G_2 4D GLS radix-z limb folding and psi-shift congruence.

On BLS12-381 (p 381-bit, subgroup order r(z) = z^4 - z^2 + 1 for
z = -0xd201000000010000):
  - generates 50 deterministic 255-bit scalars represented by four signed
    radix-z limbs k0..k3 (|k_i| <= |z|) with value s = sum k_i z^i
    (s mod r has 255 bits);
  - chooses deterministic k4 with |k4| <= |z|;
  - verifies the exact integer 5-to-4 fold identity
      (k0+k1z+k2z^2+k3z^3+k4z^4)
      - ((k0-k4)+k1z+(k2+k4)z^2+k3z^3) = k4*r(z)
    and congruence of original and folded vector modulo r;
  - verifies the exact psi-shift identity
      (k0+k1z+k2z^2+k3z^3)z
      - (-k3+k0z+(k1+k3)z^2+k2z^3) = k3*r(z)
    and that the shifted 4-limb vector represents s*z mod r.

Emits flat timing-free scalar ECDLP_RESULT_JSON.  No general o(sqrt(r)) claim.
"""
import hashlib
import json

Z = -0xD201000000010000
ABS_Z = abs(Z)
R = Z**4 - Z**2 + 1
P = ((Z - 1) ** 2 * R) // 3 + Z
NUM_TESTS = 50
SMALL_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71)


def is_probable_prime(n):
    if n < 2:
        return False
    for q in SMALL_BASES:
        if n == q:
            return True
        if n % q == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in SMALL_BASES:
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def det_signed(label, bound):
    h = hashlib.sha256(label.encode("ascii")).digest()
    v = int.from_bytes(h, "big") % (2 * bound + 1) - bound
    return v


def main():
    violations = 0
    z = Z
    r = Z**4 - Z**2 + 1
    p_prime = is_probable_prime(P)
    r_prime = is_probable_prime(R)
    if not (r == R and p_prime and r_prime):
        violations += 1

    fold_identity_ok = 0
    fold_congruence_ok = 0
    shift_identity_ok = 0
    shift_congruence_ok = 0
    scalar_255bit_ok = 0
    limbs_64bit_ok = 0
    tested = 0
    ctr = 0
    while tested < NUM_TESTS:
        limbs = [det_signed(f"T-8367:limbs:{ctr}:{i}", ABS_Z) for i in range(4)]
        k4 = det_signed(f"T-8367:k4:{ctr}", ABS_Z)
        ctr += 1
        s = sum(limbs[i] * (z**i) for i in range(4))
        if (s % r).bit_length() != 255:
            continue
        tested += 1
        scalar_255bit_ok += 1
        if all(abs(k) <= ABS_Z for k in limbs + [k4]):
            limbs_64bit_ok += 1
        else:
            violations += 1
        k0, k1, k2, k3 = limbs
        val5 = k0 + k1 * z + k2 * z**2 + k3 * z**3 + k4 * z**4
        folded = (k0 - k4) + k1 * z + (k2 + k4) * z**2 + k3 * z**3
        if val5 - folded == k4 * r:
            fold_identity_ok += 1
        else:
            violations += 1
        if (val5 - folded) % r == 0 and folded % r == val5 % r:
            fold_congruence_ok += 1
        else:
            violations += 1
        prod = (k0 + k1 * z + k2 * z**2 + k3 * z**3) * z
        shifted = -k3 + k0 * z + (k1 + k3) * z**2 + k2 * z**3
        if prod - shifted == k3 * r:
            shift_identity_ok += 1
        else:
            violations += 1
        if (prod - shifted) % r == 0 and shifted % r == (s * z) % r:
            shift_congruence_ok += 1
        else:
            violations += 1

    out = {
        "task_id": "T-8367",
        "theorem": "ECDLP.R403J0.H1",
        "p_bits": P.bit_length(),
        "r_bits": R.bit_length(),
        "p_probable_prime": p_prime,
        "r_probable_prime": r_prime,
        "tests": NUM_TESTS,
        "scalar_255bit_ok": scalar_255bit_ok,
        "limbs_64bit_ok": limbs_64bit_ok,
        "fold_identity_ok": fold_identity_ok,
        "fold_congruence_mod_r_ok": fold_congruence_ok,
        "shift_identity_ok": shift_identity_ok,
        "shift_congruence_mod_r_ok": shift_congruence_ok,
        "named_curve_required_by_task": True,
        "no_o_sqrt_r_general_ecdlp_claim": True,
        "violations": violations,
        "ok": (
            violations == 0
            and tested == NUM_TESTS
            and scalar_255bit_ok == NUM_TESTS
            and limbs_64bit_ok == NUM_TESTS
            and fold_identity_ok == NUM_TESTS
            and fold_congruence_ok == NUM_TESTS
            and shift_identity_ok == NUM_TESTS
            and shift_congruence_ok == NUM_TESTS
        ),
    }
    print("T-8367 BLS12-381 4D GLS radix-z folding/shift verifier: 50 scalars.")
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
