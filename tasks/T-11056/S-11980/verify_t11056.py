#!/usr/bin/env python3
"""Deterministic pure-stdlib census for T-11056 (ECDLP.R1031.H3).

For deterministic prime-order j = 0 pseudo-Mersenne curves
    E_b / F_p : y^2 = x^3 + b,  p = 2^k - c,  p == 1 (mod 3),
at bit sizes k in {16, 20, 24, 28}, with the least small c > 0 satisfying
p prime, p == 1 (mod 3), p == 3 (mod 4), p != 1 (mod 9), and at least one
of the six sextic-twist orders prime, this script checks:

  (1) p = 2^k - c is prime, p == 1 (mod 3), p == 3 (mod 4), p != 1 (mod 9),
      b != 0, and r = #E_b(F_p) is prime > 3 with r == 1 (mod 6);
  (2) r is certified by [r]P = O for a nonzero affine point P and the Hasse
      bound p + 1 + 2*sqrt(p) < 2r, so the cofactor is h = 1;
  (3) beta^2 + beta + 1 = 0 (mod p), lambda^2 + lambda + 1 = 0 (mod r),
      and phi(P) = (beta*x, y) = [lambda]P;
  (4) all affine points have trivial G_6 stabilizer: -1 has no fixed point
      because -b is a noncube, and phi has no fixed point because b is a
      nonsquare;
  (5) for deterministic sample points on each curve, the full six-point
      G_6 orbit is distinct, lies on the curve, has constant u = y^2, and
      satisfies the exact polynomial identity
        P_orb(X) = (X-x)(X-beta*x)(X-beta^2*x) == X^3 - (y^2 - b) mod p
      coefficient-by-coefficient;
  (6) exact 6-to-1 compression is globally enumerated on the k=16 and k=20
      curves (every valid x is grouped by u = x^3 + b; every u has exactly
      three x-preimages, i.e. six affine points y = +-sqrt(u));
  (7) explicit field-multiplication-counted decompression:
        y = u^((p+1)/4) mod p  (p == 3 mod 4),
        x = (u-b)^d mod p with 3d = 1 mod (p-1)/3 (p != 1 mod 9),
      recovers exactly the six-point orbit and has constant cost C_lift;
  (8) comparison with the calibrated sqrt(6) order-6 Pollard-rho baseline
      sqrt(pi*r/12) and the ECDLP.R1031.H3 integer work-conservation
      inequalities with B_bit = k, c = 1, W_base = ceil(sqrt((r-1)/6)),
      W_lift = C_lift*W_base, W_bit = B_bit*W_lift.

The last stdout line is ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import json
import math
import random


# ---------------------------------------------------------------------------
# Deterministic primality, Legendre symbol, EC arithmetic.
# ---------------------------------------------------------------------------
def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for q in small:
        if n % q == 0:
            return n == q
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 3, 5, 7, 11):
        if a >= n:
            continue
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


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def ec_add(P, Q, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1) % p * pow((2 * y1) % p, -1, p) % p
    else:
        m = (y2 - y1) % p * pow((x2 - x1) % p, -1, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = None
    A = P
    while n > 0:
        if n & 1:
            R = ec_add(R, A, p)
        A = ec_add(A, A, p)
        n >>= 1
    return R


# ---------------------------------------------------------------------------
# Sextic-twist traces and deterministic curve selection.
# ---------------------------------------------------------------------------
def cornacchia_traces(p):
    """Solve p = a^2 + 3b^2; return six candidate traces and (a,b)."""
    for a in range(math.isqrt(p), -1, -1):
        rem = p - a * a
        if rem >= 0 and rem % 3 == 0:
            b2 = rem // 3
            b = math.isqrt(b2)
            if b * b == b2:
                cand = sorted({2 * a, -2 * a,
                               a + 3 * b, -(a + 3 * b),
                               a - 3 * b, -(a - 3 * b)})
                return a, b, cand
    raise RuntimeError("no Cornacchia representation")


def cube_root_unity(p):
    for g in range(2, p):
        b = pow(g, (p - 1) // 3, p)
        if b != 1 and (b * b + b + 1) % p == 0:
            return b
    raise RuntimeError("no cube root of unity")


def first_point(p, b):
    for x in range(1, 5000):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            return (x, 0)
        if legendre(rhs, p) == 1:
            y = pow(rhs, (p + 1) // 4, p)  # p == 3 mod 4
            if y * y % p != rhs:
                raise RuntimeError("sqrt failure")
            return (x, min(y, p - y))
    raise RuntimeError("no affine point found")


def find_curve(k):
    c = 1
    while True:
        p = (1 << k) - c
        if (p > 3 and p % 3 == 1 and p % 4 == 3 and p % 9 != 1
                and is_prime(p)):
            a, bnorm, traces = cornacchia_traces(p)
            prime_traces = [t for t in traces
                            if p + 1 - t > 3 and is_prime(p + 1 - t)]
            if prime_traces:
                break
        c += 1
    beta = cube_root_unity(p)
    for b in range(1, 5000):
        if b % p == 0:
            continue
        P = first_point(p, b)
        if P is None or P[1] == 0:
            continue
        for t in prime_traces:
            r = p + 1 - t
            if ec_mul(r, P, p) is None:
                return {
                    "k": k, "c": c, "p": p, "b": b, "r": r, "trace": t,
                    "corn_a": a, "corn_b": bnorm, "beta": beta, "P": P,
                }
    raise RuntimeError("no prime-order twist found")


# ---------------------------------------------------------------------------
# Modular exponentiation with field-multiplication counting.
# ---------------------------------------------------------------------------
def pow_count(base, exp, p):
    """Left-to-right binary exponentiation; counts every mod-p multiplication
    (squarings and general multiplies), omitting the initial assignment."""
    base %= p
    if exp == 0:
        return 1 % p, 0
    bits = bin(exp)[2:]
    res = base
    cnt = 0
    for bit in bits[1:]:
        res = (res * res) % p
        cnt += 1
        if bit == "1":
            res = (res * base) % p
            cnt += 1
    assert res == pow(base, exp, p)
    return res, cnt


def decompress(u, p, b, beta):
    """Return roots (y candidate, orbit x roots), exact cost, and check."""
    # p == 3 (mod 4): sqrt via exponent (p+1)/4.
    y, cnt_sqrt = pow_count(u, (p + 1) // 4, p)
    assert y * y % p == u

    # p == 1 (mod 3), p != 1 (mod 9): unique cube root exponent on cubes.
    n_exp = (p - 1) // 3
    d = pow(3, -1, n_exp)
    a = (u - b) % p
    x0, cnt_cbrt = pow_count(a, d, p)
    assert x0 * x0 % p * x0 % p == a
    xs = [x0, x0 * beta % p, x0 * beta * beta % p]
    return y, xs, cnt_sqrt + cnt_cbrt, cnt_sqrt, cnt_cbrt


def orbit_of(x, y, p, beta):
    b2 = beta * beta % p
    xs = [x, beta * x % p, b2 * x % p]
    return [(xx, y % p) for xx in xs] + [(xx, (-y) % p) for xx in xs]


def check_porb(x, u, p, b, beta):
    """Exact coefficient equality P_orb(X;x,beta) == X^3-(u-b) mod p."""
    x0 = x % p
    x1 = beta * x % p
    x2 = beta * beta * x % p
    # (X-x0)(X-x1)(X-x2) = X^3 - e1 X^2 + e2 X - e3
    e1 = (x0 + x1 + x2) % p
    e2 = (x0 * x1 + x0 * x2 + x1 * x2) % p
    e3 = (x0 * x1 % p) * x2 % p
    expected_c = (b - u) % p  # X^3 - (u-b) = X^3 + (b-u)
    return e1 == 0 and e2 == 0 and ((-e3) % p) == expected_c


# ---------------------------------------------------------------------------
# Global exact 6-to-1 enumeration for moderate primes.
# ---------------------------------------------------------------------------
def enumerate_6to1(cur):
    p, b, r = cur["p"], cur["b"], cur["r"]
    beta = cur["beta"]
    u_counts = {}
    valid_x = 0
    for x in range(p):
        rhs = (x * x % p * x + b) % p
        if rhs == 0:
            raise AssertionError("unexpected 2-torsion point")
        if pow(rhs, (p - 1) // 2, p) == 1:
            valid_x += 1
            u_counts[rhs] = u_counts.get(rhs, 0) + 1
            # Verify the P_orb coefficient identity on every valid x.
            assert check_porb(x, rhs, p, b, beta), ("P_orb", x)
    assert valid_x == (r - 1) // 2, (valid_x, r)
    assert all(v == 3 for v in u_counts.values()), "not 3 x-preimages"
    assert len(u_counts) == (r - 1) // 6, "not exact 6-to-1 orbit count"
    assert (r - 1) % 6 == 0
    return valid_x, len(u_counts)


# ---------------------------------------------------------------------------
# Main audit.
# ---------------------------------------------------------------------------
def audit_curve(cur, curve_index):
    k, c, p, b, r = cur["k"], cur["c"], cur["p"], cur["b"], cur["r"]
    beta, P = cur["beta"], cur["P"]
    assert p == (1 << k) - c
    assert is_prime(p) and p % 3 == 1 and p % 4 == 3 and p % 9 != 1
    assert 1 <= b < p and (27 * b * b) % p != 0
    # Order certificate r prime > 3, cofactor 1 by Hasse bound.
    assert is_prime(r) and r > 3 and r % 6 == 1
    assert (P[1] * P[1] - (P[0] ** 3 + b)) % p == 0
    assert ec_mul(r, P, p) is None
    assert p + 1 + 2 * math.isqrt(p) + 2 < 2 * r
    # Cornacchia / sextic-twist trace certificate.
    assert 4 * p == (2 * cur["corn_a"]) ** 2 + 3 * (2 * cur["corn_b"]) ** 2
    assert r == p + 1 - cur["trace"]
    # Automorphism cube roots.
    assert beta != 1 and (beta * beta + beta + 1) % p == 0
    assert pow(beta, 3, p) == 1
    lam = cube_root_unity(r)
    assert lam != 1 and (lam * lam + lam + 1) % r == 0
    phiP = (beta * P[0] % p, P[1])
    if ec_mul(lam, P, p) != phiP:
        lam = (lam * lam) % r
        assert lam != 1 and (lam * lam + lam + 1) % r == 0
    assert ec_mul(lam, P, p) == phiP
    assert (phiP[0] ** 3 + b - phiP[1] ** 2) % p == 0
    # Trivial G_6 stabilizers: no y=0 (-b noncube) and no x=0 (b nonsquare).
    assert legendre(b, p) == -1
    assert pow((-b) % p, (p - 1) // 3, p) != 1

    # Deterministic sample points [n]P.
    rng = random.Random(11056 + k)
    scalars = [1, 2, 3, 5, 7, 11, 13, 17, 19, 23]
    scalars += [rng.randrange(1, r) for _ in range(6)]
    sample_count = 0
    decomp_count = 0
    costs = set()
    for n in scalars:
        Q = ec_mul(n, P, p)
        assert Q is not None
        x, y = Q
        u = y * y % p
        assert (y * y - (x ** 3 + b)) % p == 0
        orb = orbit_of(x, y, p, beta)
        assert len(set(orb)) == 6, ("orbit size", k, n)
        assert all((yy * yy - (xx ** 3 + b)) % p == 0 for xx, yy in orb)
        assert all(yy * yy % p == u for xx, yy in orb)
        expected_xs = sorted({x, beta * x % p, beta * beta * x % p})
        for xx, yy in orb:
            assert yy * yy % p == u
            assert xx * xx % p * xx % p == (u - b) % p
            assert check_porb(xx, u, p, b, beta), ("P_orb", k, n)
            sample_count += 1
        y_rec, xs_rec, cost, c_sqrt, c_cbrt = decompress(u, p, b, beta)
        costs.add(cost)
        assert sorted(xs_rec) == expected_xs
        assert y_rec == y or (p - y_rec) % p == y
        reconstructed = {(xx, y_rec) for xx in xs_rec} | {
            (xx, (-y_rec) % p) for xx in xs_rec
        }
        assert reconstructed == set(orb)
        decomp_count += 1

    assert len(costs) == 1
    C_lift = next(iter(costs))

    # Exact global 6-to-1 enumeration on k=16 and k=20.
    global_fiber_ok = None
    global_valid_x = None
    global_u_count = None
    if k in (16, 20):
        global_valid_x, global_u_count = enumerate_6to1(cur)
        assert global_valid_x == (r - 1) // 2
        assert global_u_count == (r - 1) // 6
        global_fiber_ok = True

    # H3 integer work-conservation census.
    num = r - 1
    W_base = max(1, math.isqrt((num + 5) // 6))
    while 6 * W_base * W_base < num:
        W_base += 1
    B_bit = k
    W_lift = C_lift * W_base
    W_bit = B_bit * W_lift
    h3_base = num <= 6 * 1 * W_base * W_base
    h3_first = (B_bit * C_lift) ** 2 * num <= 6 * 1 * W_bit * W_bit
    h3_second = num <= 6 * 1 * W_bit * W_bit
    assert h3_base and h3_first and h3_second

    # Calibrated sqrt(6) order-6 Pollard-rho baseline (expected queries).
    baseline_queries = math.sqrt(math.pi * r / 12.0)
    baseline_floor = math.sqrt((r - 1) / 6.0)
    ratio = C_lift / baseline_queries

    return {
        "k": k, "c": c, "p": p, "b": b, "r": r, "trace": cur["trace"],
        "beta": beta, "lambda": lam, "Px": P[0], "Py": P[1],
        "C_lift": C_lift, "samples": len(scalars),
        "orbit_ok": True, "porb_ok": True, "decomp_ok": True,
        "phi_lambda_ok": True, "global_6to1": global_fiber_ok,
        "global_valid_x": global_valid_x, "global_u_count": global_u_count,
        "h3_base": h3_base, "h3_first": h3_first, "h3_second": h3_second,
        "baseline_queries": round(baseline_queries, 6),
        "baseline_floor": round(baseline_floor, 6),
        "decomp_over_baseline": round(ratio, 6),
        "no_sub_sqrt": h3_first and h3_second and ratio < 1.0,
    }


def main():
    curves = [find_curve(k) for k in (16, 20, 24, 28)]
    rows = []
    total_samples = 0
    for idx, cur in enumerate(curves):
        row = audit_curve(cur, idx)
        rows.append(row)
        total_samples += row["samples"]

    print("Deterministic R1031.H3 census (k=16,20,24,28)")
    print(" k      c          p          b          r   C_lift  baseline_q  ratio")
    for x in rows:
        print(f"{x['k']:>2} {x['c']:>6} {x['p']:>10} {x['b']:>10} "
              f"{x['r']:>10} {x['C_lift']:>8} {x['baseline_queries']:>11.3f} "
              f"{x['decomp_over_baseline']:.4f}")

    summary = {
        "ok": all(
            x["orbit_ok"] and x["porb_ok"] and x["decomp_ok"]
            and x["phi_lambda_ok"] and x["h3_base"] and x["h3_first"]
            and x["h3_second"] and x["no_sub_sqrt"]
            for x in rows
        ),
        "curves_checked": len(rows),
        "k_values": ",".join(str(x["k"]) for x in rows),
        "sample_points_per_curve": rows[0]["samples"],
        "total_orbit_points_checked": total_samples * 6,
        "total_decompression_checks": sum(x["samples"] for x in rows),
        "all_pseudo_mersenne_prime": all(
            is_prime(x["p"]) and x["p"] % 3 == 1 for x in rows),
        "all_prime_order_cofactor1": all(
            is_prime(x["r"]) and x["r"] > 3 and x["r"] % 6 == 1
            for x in rows),
        "all_phi_eq_lambda": all(x["phi_lambda_ok"] for x in rows),
        "all_exact_porb_identity": all(x["porb_ok"] for x in rows),
        "all_exact_6to1_sampled": all(x["orbit_ok"] for x in rows),
        "all_exact_decompression": all(x["decomp_ok"] for x in rows),
        "k16_global_6to1": rows[0]["global_6to1"],
        "k16_affine_points": rows[0]["r"] - 1,
        "k16_u_fibers": rows[0]["global_u_count"],
        "k20_global_6to1": rows[1]["global_6to1"],
        "k20_affine_points": rows[1]["r"] - 1,
        "k20_u_fibers": rows[1]["global_u_count"],
        "all_H3_base_inequality": all(x["h3_base"] for x in rows),
        "all_H3_first_inequality": all(x["h3_first"] for x in rows),
        "all_H3_second_inequality": all(x["h3_second"] for x in rows),
        "all_no_sub_sqrt_speedup": all(x["no_sub_sqrt"] for x in rows),
        "C_lift_k16": rows[0]["C_lift"],
        "C_lift_k20": rows[1]["C_lift"],
        "C_lift_k24": rows[2]["C_lift"],
        "C_lift_k28": rows[3]["C_lift"],
        "baseline_queries_k16": rows[0]["baseline_queries"],
        "baseline_queries_k20": rows[1]["baseline_queries"],
        "baseline_queries_k24": rows[2]["baseline_queries"],
        "baseline_queries_k28": rows[3]["baseline_queries"],
        "decomp_over_baseline_k16": rows[0]["decomp_over_baseline"],
        "decomp_over_baseline_k20": rows[1]["decomp_over_baseline"],
        "decomp_over_baseline_k24": rows[2]["decomp_over_baseline"],
        "decomp_over_baseline_k28": rows[3]["decomp_over_baseline"],
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(
        summary, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
