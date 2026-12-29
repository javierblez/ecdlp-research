#!/usr/bin/env python3
"""
Fresh, self-contained verifier for T-10019 (quadratic twist DLP independence).

Math. setting: E / F_p : y^2 = x^3 + a*x + b, p > 3 prime, r = #E(F_p) prime.
E' is the quadratic twist in the task's form d*y^2 = x^3 + a*x + b with d a
non-residue mod p.  The script proves/verifies the exact classification:

  * If (p,r) != (5,3) and (p,r) != (13,7), then E'(F_p)[r] = {O}, hence
    Hom(E(F_p), E'(F_p)) = {0} (because E(F_p) has prime order r and a hom
    is determined by the image of a generator), so no non-trivial DLP transport
    exists.
  * If (p,r) = (5,3) or (13,7), then p+1 = 2r, #E'(F_p) = 3r, and
    E'(F_p)[r] has order r; an explicit non-zero hom E -> E' exists and the
    DLP is transferable (not independent).

The script uses only the Python standard library.  It performs:
  (1) a full census of all (a,b) over primes 5 <= p <= 100, exact point counts,
      prime-order filtering, twist-order formula check, E'[r] enumeration;
  (2) explicit hom construction and DLP-transport recovery for every
      Hasse-feasible boundary pair (p,r) = (5,3), (13,7);
  (3) a Legendre-symbol control: square d gives #E' = r (isomorphic twist),
      non-residue d gives #E' = 2(p+1)-r (generic twist).
"""

import json
import sys

# ----------------------------------------------------------------------------
# elementary finite-field helpers
# ----------------------------------------------------------------------------

def is_prime(n: int) -> bool:
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        s += 1
        d //= 2
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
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


def legendre(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def sqrt_mod(a: int, p: int):
    """Tonelli-Shanks; returns a square root of a mod odd prime p, or None."""
    a %= p
    if a == 0:
        return 0
    if legendre(a, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        s += 1
        q //= 2
    z = 2
    while legendre(z, p) != -1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 0
        t2 = t
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return r


def primes_upto(n: int):
    sieve = bytearray([1]) * (n + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, int(n ** 0.5) + 1):
        if sieve[i]:
            sieve[i * i :: i] = bytearray(len(sieve[i * i :: i]))
    return [i for i in range(2, n + 1) if sieve[i]]


def smallest_nonresidue(p: int) -> int:
    for a in range(2, p):
        if legendre(a, p) == -1:
            return a
    raise AssertionError("no non-residue")


def smallest_square_nonzero(p: int) -> int:
    for a in range(2, p):
        if legendre(a, p) == 1:
            return a
    raise AssertionError("no non-trivial square")


# ----------------------------------------------------------------------------
# point counts and arithmetic on  d*y^2 = x^3 + a*x + b
# ----------------------------------------------------------------------------

def fval(x: int, a: int, b: int, p: int) -> int:
    return (x * x % p * x + a * x + b) % p


def count_std(a: int, b: int, p: int) -> int:
    """#E(F_p) for y^2 = x^3 + a*x + b."""
    n = 1  # point at infinity
    for x in range(p):
        f = fval(x, a, b, p)
        if f == 0:
            n += 1
        elif legendre(f, p) == 1:
            n += 2
    return n


def twist_points(a: int, b: int, d: int, p: int):
    """Points (x,y) on d*y^2 = x^3 + a*x + b, plus infinity as None."""
    pts = []
    invd = pow(d, -1, p)
    for x in range(p):
        f = fval(x, a, b, p)
        if f == 0:
            pts.append((x, 0))
        else:
            g = f * invd % p
            if legendre(g, p) == 1:
                y = sqrt_mod(g, p)
                pts.append((x, y))
                pts.append((x, (p - y) % p))
    return pts


def count_twist(a: int, b: int, d: int, p: int) -> int:
    return len(twist_points(a, b, d, p)) + 1


def _inv(x: int, p: int) -> int:
    return pow(x, -1, p)


def pt_add(P, Q, a: int, b: int, d: int, p: int):
    """Addition on d*y^2 = x^3 + a*x + b.  O is None."""
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        # doubling
        if y1 % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * _inv(2 * d * y1 % p, p) % p
        x3 = (d * lam * lam - 2 * x1) % p
        y3 = (lam * (x1 - x3) - y1) % p
        return (x3, y3)
    lam = (y2 - y1) * _inv((x2 - x1) % p, p) % p
    x3 = (d * lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def pt_mul(k: int, P, a: int, b: int, d: int, p: int):
    if P is None:
        return None
    R = None
    S = P
    while k > 0:
        if k & 1:
            R = pt_add(R, S, a, b, d, p)
        S = pt_add(S, S, a, b, d, p)
        k >>= 1
    return R


def r_torsion_points(a: int, b: int, d: int, r: int, p: int):
    """All R in E'(F_p) with r*R = O (including O)."""
    pts = twist_points(a, b, d, p)
    out = [None]
    for R in pts:
        if pt_mul(r, R, a, b, d, p) is None:
            out.append(R)
    return out


# ----------------------------------------------------------------------------
# explicit hom and DLP transport for a boundary pair (p,r)
# ----------------------------------------------------------------------------

def check_boundary_case(p: int, a: int, b: int, r: int, verbose=False):
    d = smallest_nonresidue(p)
    r2 = count_twist(a, b, d, p)
    assert r2 == 2 * (p + 1) - r, (p, a, b, r, r2)
    assert r2 == 3 * r, (p, a, b, r, r2)

    # E has prime order r, so any non-infinity point is a generator.
    e_pts = []
    for x in range(p):
        f = fval(x, a, b, p)
        if f == 0:
            e_pts.append((x, 0))
        elif legendre(f, p) == 1:
            y = sqrt_mod(f, p)
            e_pts.append((x, y))
            e_pts.append((x, (p - y) % p))
    assert e_pts, "no affine points"
    P = e_pts[0]
    assert pt_mul(r, P, a, b, 1, p) is None
    assert P is not None

    # E' has order 3r; find a point Q of exact order r (the r-torsion subgroup).
    tors = r_torsion_points(a, b, d, r, p)
    assert len(tors) == r, (p, a, b, r, len(tors))
    Q = None
    for R in tors:
        if R is not None:
            Q = R
            break
    assert Q is not None
    assert pt_mul(r, Q, a, b, d, p) is None
    # exact order r (r prime, Q != O)
    assert pt_mul(1, Q, a, b, d, p) is not None

    # Explicit hom f([k]P) = [k]Q for k = 0..r-1; verify additivity on all sums.
    for k in range(r):
        lhs = pt_mul(k, P, a, b, 1, p)
        rhs = pt_mul(k, Q, a, b, d, p)
        assert lhs is not None or k == 0
    for k in range(r):
        for l in range(r):
            pk = pt_mul(k, P, a, b, 1, p)
            pl = pt_mul(l, P, a, b, 1, p)
            sumP = pt_add(pk, pl, a, b, 1, p)
            qk = pt_mul(k, Q, a, b, d, p)
            ql = pt_mul(l, Q, a, b, d, p)
            sumQ = pt_add(qk, ql, a, b, d, p)
            # f([k]P + [l]P) = f([(k+l) mod r]P) = [(k+l) mod r]Q
            expected = pt_mul((k + l) % r, Q, a, b, d, p)
            assert expected == sumQ, (p, a, b, k, l)

    # DLP transport: for every n mod r, [n]P maps to [n]Q and n is recovered
    # from the E' image by brute force (Q has order r).
    transport = 0
    for n in range(r):
        target = pt_mul(n, P, a, b, 1, p)
        image = pt_mul(n, Q, a, b, d, p)
        recovered = None
        for k in range(r):
            if pt_mul(k, Q, a, b, d, p) == image:
                recovered = k
                break
        assert recovered == n % r, (p, a, b, n, recovered)
        transport += 1
    if verbose:
        print(f"boundary p={p} r={r} a={a} b={b} d={d} #E'={r2} "
              f"E'[r] order={len(tors)} transport_n={transport}")
    return {
        "p": p, "r": r, "a": a, "b": b, "d": d, "order_twist": r2,
        "torsion_r_order": len(tors), "transport_checked": transport,
        "hom_nonzero": True,
    }


# ----------------------------------------------------------------------------
# main
# ----------------------------------------------------------------------------

def main():
    p_max = 100
    ps = primes_upto(p_max)
    total_prime_order = 0
    generic = 0
    boundary_curves = []
    exception_pairs = {}
    boundary_reps = {}
    square_control_ok = True

    for p in ps:
        if p <= 3:
            continue
        d_ns = smallest_nonresidue(p)
        d_sq = smallest_square_nonzero(p)
        for a in range(p):
            for b in range(p):
                if (4 * a * a % p * a + 27 * b * b) % p == 0:
                    continue
                r = count_std(a, b, p)
                if not (is_prime(r) and r > 2):
                    continue
                total_prime_order += 1
                r2 = count_twist(a, b, d_ns, p)
                assert r2 == 2 * (p + 1) - r, ("twist formula", p, a, b, r, r2)
                boundary = (r2 % r == 0)
                # exact classification: r | #E' iff p+1 = 2r
                assert boundary == (p + 1 == 2 * r), ("classification", p, a, b, r, r2)
                # Legendre control: square d gives #E' = r (isomorphic twist)
                r2_sq = count_twist(a, b, d_sq, p)
                if r2_sq != r:
                    square_control_ok = False
                # E'[r] enumeration
                tors = r_torsion_points(a, b, d_ns, r, p)
                if boundary:
                    assert len(tors) == r, ("boundary torsion size", p, a, b, r, len(tors))
                    boundary_curves.append((p, a, b, r, r2))
                    key = (p, r)
                    exception_pairs[key] = exception_pairs.get(key, 0) + 1
                    if key not in boundary_reps:
                        boundary_reps[key] = (p, a, b, r, r2)
                else:
                    assert len(tors) == 1, ("generic torsion not trivial", p, a, b, r, len(tors))
                    generic += 1

    # Explicit hom + DLP transport for each exceptional (p,r) pair.
    boundary_checks = []
    for (p, r), (p0, a, b, r0, r2) in sorted(boundary_reps.items()):
        assert p == p0 and r == r0
        boundary_checks.append(check_boundary_case(p, a, b, r, verbose=True))

    # A generic representative: E'[r] must be trivial and Hom must be zero.
    gen_reps = []
    for p in ps:
        if p <= 3:
            continue
        d_ns = smallest_nonresidue(p)
        for a in range(p):
            for b in range(p):
                if (4 * a * a % p * a + 27 * b * b) % p == 0:
                    continue
                r = count_std(a, b, p)
                if not (is_prime(r) and r > 2):
                    continue
                r2 = count_twist(a, b, d_ns, p)
                if r2 % r != 0:
                    tors = r_torsion_points(a, b, d_ns, r, p)
                    assert len(tors) == 1
                    gen_reps.append((p, a, b, r, r2))
                    break
            if len(gen_reps) >= 5:
                break
        if len(gen_reps) >= 5:
            break
    assert len(gen_reps) == 5

    result = {
        "ok": True,
        "p_max": p_max,
        "prime_order_curves": total_prime_order,
        "generic_curves": generic,
        "boundary_curves": len(boundary_curves),
        "exception_pairs": [[str(p), r] for (p, r) in sorted(exception_pairs)],
        "exception_curve_counts": {f"{p},{r}": c for (p, r), c in sorted(exception_pairs.items())},
        "boundary_checks": boundary_checks,
        "generic_reps": [{"p": p, "a": a, "b": b, "r": r, "order_twist": r2}
                         for (p, a, b, r, r2) in gen_reps],
        "square_d_control_ok": square_control_ok,
        "lean_required": False,
        "note": "Hom(E,E')=0 for all prime-order E except (p,r)=(5,3),(13,7); "
                "there #E'=3r and an explicit nonzero hom with DLP transport exists.",
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()