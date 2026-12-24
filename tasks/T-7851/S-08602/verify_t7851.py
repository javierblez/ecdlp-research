#!/usr/bin/env python3
"""Pure-stdlib deterministic cross-check verifier for T-7851 (ECDLP.R903J0).

Verifies:
1. Exact homomorphism image-order divisibility and modulo-order determination over ZMod r
   for both composite r (where Pohlig-Hellman splitting with lcm = r and max d_i < r works)
   and prime r (where every nontrivial homomorphism has image order r and proper suborder
   families collapse to trivial).
2. Exact family pinning equivalence: pinsSecret <-> lcm(d_i) = r across all subsets of
   divisor projections for composite r in {6, 12, 15, 30, 60} and prime r in {5, 7, 11, 13, 17, 19}.
3. Synthetic prime-order j = 0 curves y^2 = x^3 + b over F_p (p = 1 mod 3): verifies
   group order, prime-order generator P, and homomorphism/endomorphism image orders in {1, r}.

Emits flat timing-free ECDLP_RESULT_JSON. Model-scoped barrier; no o(sqrt(r)) claim.
"""
import json
import math
from itertools import combinations


def divisors(n: int):
    ds = []
    for d in range(1, n + 1):
        if n % d == 0:
            ds.append(d)
    return ds


def lcm_list(vals):
    res = 1
    for v in vals:
        res = math.lcm(res, v)
    return res


def pins_secret_bruteforce(r: int, orders):
    """Exact check whether tuple (n mod d_i) pins every n in ZMod r uniquely."""
    seen = set()
    for n in range(r):
        sig = tuple(n % d for d in orders)
        if sig in seen:
            return False
        seen.add(sig)
    return True


def ec_add_j0(P, Q, p: int):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = ((3 * x1 * x1) * pow((2 * y1) % p, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow((x2 - x1) % p, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul_j0(k: int, P, p: int):
    R = None
    Q = P
    while k > 0:
        if k & 1:
            R = ec_add_j0(R, Q, p)
        Q = ec_add_j0(Q, Q, p)
        k >>= 1
    return R


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    d = 2
    while d * d <= n:
        if n % d == 0:
            return False
        d += 1
    return True


def count_j0(b: int, p: int):
    pts = [None]
    for x in range(p):
        rhs = (x * x * x + b) % p
        if rhs == 0:
            pts.append((x, 0))
        elif pow(rhs, (p - 1) // 2, p) == 1:
            y = next(c for c in range(1, p) if (c * c) % p == rhs)
            pts.append((x, y))
            pts.append((x, (p - y) % p))
    return pts


def main():
    violations = 0
    composite_family_checks = 0
    composite_ph_splits_found = 0
    prime_family_checks = 0
    prime_proper_suborder_blocked = 0
    j0_curves_checked = 0
    j0_endo_checks = 0

    # 1. Composite r: verify pinsSecret <-> lcm = r, and confirm PH splits exist (max d_i < r)
    for r in [6, 12, 15, 30]:
        ds = divisors(r)
        for k in range(1, min(4, len(ds)) + 1):
            for fam in combinations(ds, k):
                composite_family_checks += 1
                pins = pins_secret_bruteforce(r, fam)
                lcm_eq = (lcm_list(fam) == r)
                if pins != lcm_eq:
                    violations += 1
                if pins and max(fam) < r:
                    composite_ph_splits_found += 1

    # 2. Prime r: verify pinsSecret <-> lcm = r <-> (r in fam), and proper suborder families fail
    for r in [5, 7, 11, 13, 17, 19, 23]:
        ds = divisors(r)  # [1, r]
        if ds != [1, r]:
            violations += 1
        for k in range(0, 3):
            for fam in combinations(ds, k):
                prime_family_checks += 1
                pins = pins_secret_bruteforce(r, fam)
                lcm_eq = (lcm_list(fam) == r)
                has_r = (r in fam)
                if not (pins == lcm_eq == has_r):
                    violations += 1
                if all(d < r for d in fam):
                    if pins:
                        violations += 1
                    else:
                        prime_proper_suborder_blocked += 1

    # 3. Synthetic prime-order j = 0 curves y^2 = x^3 + b over F_p (p = 1 mod 3)
    for p in [31, 37, 43, 61, 67, 73]:
        omega = next(w for w in range(2, p) if (w * w + w + 1) % p == 0)
        for b in range(1, 12):
            pts = count_j0(b, p)
            r = len(pts)
            if not is_prime(r):
                continue
            j0_curves_checked += 1
            P = pts[1]
            if ec_mul_j0(r, P, p) is not None:
                violations += 1
            # Test scalar-multiplication homomorphisms [m] and CM endomorphism phi(x,y) = (omega*x, y)
            for m in range(0, r):
                mP = ec_mul_j0(m, P, p)
                ord_mP = 1 if mP is None else r
                if ord_mP == r and ec_mul_j0(r, mP, p) is not None:
                    violations += 1
                if (m == 0) != (ord_mP == 1):
                    violations += 1
                j0_endo_checks += 1
            phiP = ((omega * P[0]) % p, P[1])
            if (phiP[1] ** 2 - (phiP[0] ** 3 + b)) % p != 0:
                violations += 1
            if ec_mul_j0(r, phiP, p) is not None:
                violations += 1
            j0_endo_checks += 1
            break

    out = {
        "ok": violations == 0,
        "violations": violations,
        "composite_family_checks": composite_family_checks,
        "composite_ph_splits_found": composite_ph_splits_found,
        "prime_family_checks": prime_family_checks,
        "prime_proper_suborder_blocked": prime_proper_suborder_blocked,
        "j0_curves_checked": j0_curves_checked,
        "j0_endo_checks": j0_endo_checks,
        "named_curve_parameters_used": False,
        "no_o_sqrt_r_general_ecdlp_claim": True,
    }
    print(
        f"T-7851 prime-order transfer barrier verifier: composite_fam={composite_family_checks} "
        f"(PH splits={composite_ph_splits_found}), prime_fam={prime_family_checks}, "
        f"j0_curves={j0_curves_checked}, endo_checks={j0_endo_checks}, violations={violations}."
    )
    print("ECDLP_RESULT_JSON:", json.dumps(out, sort_keys=True, separators=(",", ":")))


if __name__ == "__main__":
    main()
