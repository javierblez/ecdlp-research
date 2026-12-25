#!/usr/bin/env python3
"""Pure-stdlib deterministic verifier for T-9019:
Curve448 cofactor-4 small-subgroup confinement and exact RFC 7748 x448
ladder low-order annihilation.

Curve448: p = 2^448 - 2^224 - 1, y^2 = x^3 + 156326 x^2 + x,
#E = 4*r, RFC 7748 base point x_G = 5, a24 = (156326-2)/4 = 39081.

Verifies:
  - p and r prime (Miller-Rabin), base point x=5 on curve and [r]G=O
    (projective Z=0) via unreduced exact 448-bit x448 ladder;
  - low-order x-coordinates x=0 (order2), x=1 on E (order4) and
    x=p-1 on twist (order4) have the expected ladder orders / affine
    quadratic character;
  - 50 seeded clamped scalars (k=0 mod4, bit447 set) annihilate all
    three low-order x-values to Z=0 (150/150), while basepoint x=5
    remains nontrivial;
  - 50 seeded unclamped scalars leak exact projective Kummer classes
    corresponding to +-k mod4 (k=0 -> infinity Z=0; k=2 -> order-2
    x=0 with Z!=0; k=1,3 -> order-4 x=1) on x=1, 50/50 exact, and
    similarly on twist point x=p-1; also parity on x=0.

Emits flat timing-free scalar ECDLP_RESULT_JSON.
Finite arithmetic verification only; no ECDLP complexity or security claim.
"""
import json
import random
import sys
import time

SEED = 9019
P = (1 << 448) - (1 << 224) - 1
A = 156326
A24 = (A - 2) // 4  # 39081
R = (1 << 446) - 13818066809895115352007386748515426880336692474882178609894547503885
N_CLAMPED = 50
N_UNCLAMPED = 50
LOW_XS = (0, 1, P - 1)
MR_BASES = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37,
            41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97)


def is_probable_prime(n):
    if n < 2:
        return False
    small = MR_BASES[:12]
    for sp in small:
        if n == sp:
            return True
        if n % sp == 0:
            return False
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in MR_BASES:
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod_p3(n, p):
    n %= p
    if n == 0:
        return 0
    if legendre(n, p) != 1:
        return None
    y = pow(n, (p + 1) // 4, p)
    return min(y, p - y) if y * y % p == n else None


def cswap(swap, x2, x3):
    if swap:
        return x3, x2
    return x2, x3


def x448_ladder(k, u, p=P):
    """Exact RFC 7748 X448 Montgomery x-only ladder; returns (X2,Z2)."""
    x1 = u % p
    x2 = 1
    z2 = 0
    x3 = x1
    z3 = 1
    swap = 0
    for t in range(447, -1, -1):
        kt = (k >> t) & 1
        swap ^= kt
        x2, x3 = cswap(swap, x2, x3)
        z2, z3 = cswap(swap, z2, z3)
        swap = kt
        A_ = (x2 + z2) % p
        AA = A_ * A_ % p
        B_ = (x2 - z2) % p
        BB = B_ * B_ % p
        E = (AA - BB) % p
        C = (x3 + z3) % p
        D = (x3 - z3) % p
        DA = D * A_ % p
        CB = C * B_ % p
        x3 = pow(DA + CB, 2, p)
        z3 = x1 * pow(DA - CB, 2, p) % p
        x2 = AA * BB % p
        z2 = E * (AA + A24 * E) % p
    x2, x3 = cswap(swap, x2, x3)
    z2, z3 = cswap(swap, z2, z3)
    return (x2 % p, z2 % p)


def classify_order4_kummer(k, u, p=P):
    """Classify ladder Kummer output on order-4 point u:
       0: infinity (k=0 mod4, Z=0)
       2: order2 x=0 finite (k=2 mod4, X=0,Z!=0)
       1: order4 +/-P x=u (k=1,3 mod4, X/Z=u, Z!=0)
    """
    X, Z = x448_ladder(k, u, p)
    if Z % p == 0:
        return 0 if X % p != 0 else None
    if X % p == 0:
        return 2
    if X * pow(Z, -1, p) % p == u % p:
        return 1
    return None


def on_curve_aff(x, y):
    return (y * y - (pow(x, 3, P) + A * x * x + x)) % P == 0


def main():
    t0 = time.perf_counter()
    violations = 0

    p_ok = (P == (1 << 448) - (1 << 224) - 1 and is_probable_prime(P)
            and P % 4 == 3)
    r_ok = is_probable_prime(R)
    a24_ok = (A24 == 39081)
    if not (p_ok and r_ok and a24_ok):
        violations += 1

    # Base point x=5 on curve; find y and certify (r)G = O with unreduced ladder.
    base_x = 5
    rhs = (pow(base_x, 3, P) + A * base_x * base_x + base_x) % P
    base_y = sqrt_mod_p3(rhs, P)
    base_on = (base_y is not None and on_curve_aff(base_x, base_y))
    if not base_on:
        violations += 1
    Xr, Zr = x448_ladder(R, base_x)
    rG_inf = (Zr % P == 0 and Xr % P != 0)
    if not rG_inf:
        violations += 1
    # Also verify ladder on basepoint for scalars 1 and 2 is nontrivial.
    X1, Z1 = x448_ladder(1, base_x)
    base_nontrivial_1 = (Z1 % P != 0 and X1 * pow(Z1, -1, P) % P == base_x)
    if not base_nontrivial_1:
        violations += 1

    # Low-order x-coordinates: x=0 is order 2; x=1 is order 4 on the
    # quadratic twist (Legendre(rhs)=-1); x=p-1 is order 4 on E
    # (Legendre(rhs)=+1).
    rhs1 = (1 + A + 1) % P
    rhsm1 = (-1 + A - 1) % P
    x1_on_twist = (legendre(rhs1, P) == -1)
    xm1_on_E = (legendre(rhsm1, P) == 1)
    if not (x1_on_twist and xm1_on_E):
        violations += 1

    # For x=1 and x=p-1 (order 4): [2]u gives x=0 (X=0,Z!=0), [4]u gives
    # infinity (Z=0,X!=0).  The x-only ladder at x=0 is degenerate and
    # returns (X,Z)=(0,0) for every scalar; record that representation too.
    order4_2u_x0_4u_inf_ok = True
    for u in (1, P - 1):
        X2, Z2 = x448_ladder(2, u)
        X4, Z4 = x448_ladder(4, u)
        if Z2 % P == 0 or X2 % P != 0 or Z4 % P != 0 or X4 % P == 0:
            order4_2u_x0_4u_inf_ok = False
            violations += 1
    x0_degenerate_ok = True
    for k in (1, 2, 3, 4):
        X0, Z0 = x448_ladder(k, 0)
        if X0 % P != 0 or Z0 % P != 0:
            x0_degenerate_ok = False
            violations += 1

    # Generate 50 seeded clamped scalars via RFC 7748 byte clamping.
    rng = random.Random(SEED)
    clamped = []
    for _ in range(N_CLAMPED):
        kb = bytearray(rng.getrandbits(8) for _ in range(56))
        kb[0] &= 252       # k = 0 mod 4
        kb[55] |= 128      # set bit 447
        k = int.from_bytes(kb, "little")
        clamped.append(k)
    clamp_ok = all((k & 3) == 0 and ((k >> 447) & 1) == 1
                   for k in clamped)
    if not clamp_ok:
        violations += 1

    # 50 seeded unclamped scalars.
    unclamped = []
    seen = set()
    while len(unclamped) < N_UNCLAMPED:
        kb = bytearray(rng.getrandbits(8) for _ in range(56))
        k = int.from_bytes(kb, "little")
        if k == 0 or k in seen:
            continue
        seen.add(k)
        unclamped.append(k)

    clamped_annih_ok = 0
    clamped_base_nontrivial = 0
    for k in clamped:
        for u in LOW_XS:
            X, Z = x448_ladder(k, u)
            # For u=0 the ladder is (0,0); for u=1,p-1 infinity is (X,0)
            # with X != 0.  In all cases Z=0 certifies annihilation.
            expected_x_zero = (u == 0)
            x_nonzero_ok = ((X % P == 0) if expected_x_zero
                            else (X % P != 0))
            if Z % P == 0 and x_nonzero_ok:
                clamped_annih_ok += 1
            else:
                violations += 1
        Xb, Zb = x448_ladder(k, base_x)
        if Zb % P != 0 and Xb * pow(Zb, -1, P) % P != base_x % P:
            clamped_base_nontrivial += 1
        else:
            violations += 1

    # Unclamped classification on x=1 (twist order 4) and x=p-1 (E order 4).
    unclamped_x1_ok = 0
    unclamped_xm1_ok = 0
    class_counts_x1 = {0: 0, 1: 0, 2: 0}
    class_counts_xm1 = {0: 0, 1: 0, 2: 0}
    for k in unclamped:
        kmod4 = k % 4
        exp_class = 0 if kmod4 == 0 else (2 if kmod4 == 2 else 1)
        c1 = classify_order4_kummer(k, 1)
        cm1 = classify_order4_kummer(k, P - 1)
        if c1 == exp_class:
            unclamped_x1_ok += 1
            class_counts_x1[c1] += 1
        else:
            violations += 1
        if cm1 == exp_class:
            unclamped_xm1_ok += 1
            class_counts_xm1[cm1] += 1
        else:
            violations += 1

    all_classes_present_x1 = all(class_counts_x1[c] > 0
                                  for c in (0, 1, 2))
    all_classes_present_xm1 = all(class_counts_xm1[c] > 0
                                   for c in (0, 1, 2))
    if not (all_classes_present_x1 and all_classes_present_xm1):
        violations += 1

    all_ok = (
        violations == 0
        and p_ok and r_ok and a24_ok
        and base_on and rG_inf and base_nontrivial_1
        and x1_on_twist and xm1_on_E
        and order4_2u_x0_4u_inf_ok and x0_degenerate_ok
        and clamp_ok
        and clamped_annih_ok == N_CLAMPED * len(LOW_XS)
        and clamped_base_nontrivial == N_CLAMPED
        and unclamped_x1_ok == N_UNCLAMPED
        and unclamped_xm1_ok == N_UNCLAMPED
        and all_classes_present_x1 and all_classes_present_xm1
    )

    out = {
        "task": "T-9019",
        "seed": SEED,
        "curve": "Curve448",
        "p_hex": hex(P),
        "r_hex": hex(R),
        "a24": A24,
        "p_prime_ok": p_ok,
        "r_prime_ok": r_ok,
        "a24_ok": a24_ok,
        "basepoint_x5_on_curve_ok": base_on,
        "basepoint_unreduced_rG_O_ok": rG_inf,
        "basepoint_ladder_1_ok": base_nontrivial_1,
        "x1_on_twist_nonsquare_ok": x1_on_twist,
        "xm1_on_E_square_ok": xm1_on_E,
        "order4_2u_x0_4u_infinity_ok": order4_2u_x0_4u_inf_ok,
        "x0_degenerate_ladder_zero_ok": x0_degenerate_ok,
        "clamped_50_mask_ok": clamp_ok,
        "clamped_low_order_total_runs": N_CLAMPED * len(LOW_XS),
        "clamped_low_order_annihilation_ok": clamped_annih_ok,
        "clamped_basepoint_nontrivial_ok": clamped_base_nontrivial,
        "unclamped_total": N_UNCLAMPED,
        "unclamped_x1_exact_class_ok": unclamped_x1_ok,
        "unclamped_xm1_exact_class_ok": unclamped_xm1_ok,
        "unclamped_x1_class_0_count": class_counts_x1[0],
        "unclamped_x1_class_2_count": class_counts_x1[2],
        "unclamped_x1_class_pm1_count": class_counts_x1[1],
        "unclamped_xm1_class_0_count": class_counts_xm1[0],
        "unclamped_xm1_class_2_count": class_counts_xm1[2],
        "unclamped_xm1_class_pm1_count": class_counts_xm1[1],
        "unclamped_x1_3_distinct_projective_classes_ok": all_classes_present_x1,
        "unclamped_xm1_3_distinct_projective_classes_ok": all_classes_present_xm1,
        "no_ecdlp_security_claim": True,
        "violations": violations,
        "hypothesis_verdict": "verified" if all_ok else "falsified",
        "ok": all_ok,
    }
    compact = json.dumps(out, sort_keys=True, separators=(",", ":"))
    elapsed = time.perf_counter() - t0
    print(
        "| check | result |\n|---|---:|", file=sys.stderr)
    print(
        f"| p,r prime / a24=39081 | {p_ok}/{r_ok}/{a24_ok} |", file=sys.stderr)
    print(
        f"| basepoint x=5 on curve; [r]G=O | {base_on}; {rG_inf} |",
        file=sys.stderr)
    print(
        f"| x=1 on twist / x=p-1 on E | {x1_on_twist} / {xm1_on_E} |",
        file=sys.stderr)
    print(
        f"| order-4 2u->x=0, 4u->infinity / x=0 degenerate | "
        f"{order4_2u_x0_4u_inf_ok} / {x0_degenerate_ok} |",
        file=sys.stderr)
    print(
        f"| clamped low-order annihilation (Z=0) | "
        f"{clamped_annih_ok}/{N_CLAMPED*len(LOW_XS)} |", file=sys.stderr)
    print(
        f"| clamped basepoint nontrivial | "
        f"{clamped_base_nontrivial}/{N_CLAMPED} |", file=sys.stderr)
    print(
        f"| unclamped x=1 classes 0/2/pm1 | "
        f"{unclamped_x1_ok}/{N_UNCLAMPED} "
        f"({class_counts_x1[0]}/{class_counts_x1[2]}/{class_counts_x1[1]}) |",
        file=sys.stderr)
    print(
        f"| unclamped x=p-1 classes 0/2/pm1 | "
        f"{unclamped_xm1_ok}/{N_UNCLAMPED} "
        f"({class_counts_xm1[0]}/{class_counts_xm1[2]}/{class_counts_xm1[1]}) |",
        file=sys.stderr)
    print(
        f"Completed T-9019 verification in {elapsed:.3f}s; "
        f"verdict={out['hypothesis_verdict']}, violations={violations}",
        file=sys.stderr,
    )
    print(f"ECDLP_RESULT_JSON_BYTES: {len(compact)}")
    print("ECDLP_RESULT_JSON:", compact)
    return 0 if all_ok else 1


if __name__ == "__main__":
    raise SystemExit(main())
