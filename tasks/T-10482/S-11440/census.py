#!/usr/bin/env python3
"""
T-10482: deterministic pure-stdlib census for j = 0 curves over
pseudo-Mersenne primes p = 2^k - c = 6m + 1 (k in {16,20,24,28,32}).

Checks, for all six sextic classes of F_p^* / (F_p^*)^6:
  (1) the six class representatives b_i = g^i split as 2 primitive classes
      (i in {1,5}: b^((p-1)/2) = -1 and b^((p-1)/3) != 1) and 4 nonprimitive;
  (2) exact curve orders of all six classes via the six CM traces
      t in {+/-L, +/-(L+9M)/2, +/-(L-9M)/2} from 4p = L^2 + 27M^2,
      with the class-to-trace map verified to be a bijection;
  (3) 100% of prime-order classes lie among the two primitive classes and
      0% lie among the four nonprimitive classes;
  (4) G_6 = <-1, phi> acts strictly freely on E_b(F_p) \\ {O}, with an
      exhaustive check over all r-1 nonidentity points of the k=16 curve and
      deterministic samples for the larger curves;
  (5) psi_u(x,y) = (u^2 x, u^3 y) transfers [n]P = Q identically between
      E_b and E_{u^6 b}, and its cost comparison with the calibrated
      sqrt(6) order-6 Pollard-rho baseline T6 = sqrt(pi*(r-1)/12).
Pure Python 3 standard library only; deterministic; runtime << 90 s.
Final stdout line: {"ok": true}
"""

import json
import math
import random


# Certified pseudo-Mersenne data (k, c, p, L, M), p = 2^k - c, 4p = L^2 + 27M^2.
PRIME_DATA = [
    (16, 15, 65521, 169, 93),
    (20, 3, 1048573, 1217, 317),
    (24, 3, 16777213, 622, 1572),
    (28, 309, 268435147, 12479, 5831),
    (32, 315, 4294966981, 124682, 7780),
]

SEED = 10482


def sieve_primes(limit):
    bs = bytearray(b"\x01") * (limit + 1)
    bs[0:2] = b"\x00\x00"
    for i in range(2, math.isqrt(limit) + 1):
        if bs[i]:
            bs[i * i::i] = b"\x00" * (((limit - i * i) // i) + 1)
    return [i for i in range(2, limit + 1) if bs[i]]


PRIMES = sieve_primes(70000)


def is_prime(n):
    if n < 2:
        return False
    for q in PRIMES:
        if q * q > n:
            return True
        if n % q == 0:
            return n == q
    return True


def factor_trial(n):
    fs = []
    rem = n
    for q in PRIMES:
        if q * q > rem:
            break
        if rem % q == 0:
            c = 0
            while rem % q == 0:
                rem //= q
                c += 1
            fs.append((q, c))
    if rem > 1:
        fs.append((rem, 1))
    return fs


def primitive_root(p):
    fs = [q for q, _ in factor_trial(p - 1)]
    for g in range(2, p):
        if all(pow(g, (p - 1) // q, p) != 1 for q in fs):
            return g
    raise RuntimeError("primitive root not found")


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, t2 = 1, (t * t) % p
        while t2 != 1:
            t2 = (t2 * t2) % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b * b) % p
        t = (t * c) % p
        r = (r * b) % p
    return r


def on_curve(P, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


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
        if y1 == 0:
            return None
        lam = (3 * x1 * x1) * pow(2 * y1, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, p)
        Q = ec_add(Q, Q, p)
        n >>= 1
    return R


def find_point(p, b, start=1):
    """Return a nonidentity affine point on y^2 = x^3 + b."""
    x = start
    while x < p:
        v = (x * x * x + b) % p
        y = sqrt_mod(v, p)
        if y is not None and y != 0:
            return (x, y)
        x += 1
    raise RuntimeError("point not found")


def orbit_g6(P, beta, p):
    """Orbit of P under G6 = <-1, phi>, phi(x,y) = (beta*x, y)."""
    x, y = P
    out = []
    xj = x
    for _ in range(3):
        out.append((xj, y))
        out.append((xj, (-y) % p))
        xj = (xj * beta) % p
    return out


def fail(msg):
    raise AssertionError(msg)


def main():
    rng = random.Random(SEED)
    total_curves = 0
    prime_curves = 0
    prime_in_primitive = 0
    prime_in_nonprimitive = 0
    class_prime_counts = [0] * 6
    total_orbits_checked = 0
    dstats = {}
    rows = []

    for (k, c, p, L, M) in PRIME_DATA:
        # --- certify p, pseudo-Mersenne form, CM representation, p = 6m+1 ---
        if p != (1 << k) - c:
            fail(f"p != 2^{k} - {c}")
        if not is_prime(p):
            fail(f"p={p} not certified prime by trial division")
        if (p - 1) % 6 != 0:
            fail(f"p={p} not 1 mod 6")
        if L * L + 27 * M * M != 4 * p:
            fail(f"CM representation failed for p={p}")
        m = (p - 1) // 6
        if 6 * m != p - 1:
            fail("m mismatch")

        traces = [L, -L, (L + 9 * M) // 2, -(L + 9 * M) // 2,
                  (L - 9 * M) // 2, -(L - 9 * M) // 2]
        if len(set(traces)) != 6:
            fail("traces not six distinct values")
        orders = [p + 1 - t for t in traces]
        if any(o <= 0 for o in orders):
            fail("nonpositive curve order candidate")

        g = primitive_root(p)
        beta = pow(g, (p - 1) // 3, p)
        if beta == 1 or (beta * beta + beta + 1) % p != 0:
            fail("bad order-3 root beta")

        # --- six sextic classes b_i = g^i and primitive predicate ---
        class_reps = [pow(g, i, p) for i in range(6)]
        primitive_class = []
        for i, b in enumerate(class_reps):
            prim = (pow(b, (p - 1) // 2, p) == p - 1 and
                    pow(b, (p - 1) // 3, p) != 1)
            primitive_class.append(prim)
        if sum(primitive_class) != 2:
            fail(f"primitive class count != 2 for p={p}")
        if not all(primitive_class[i] == (i in (1, 5)) for i in range(6)):
            fail("primitive classes are not indices 1 and 5")

        # For k=16, exhaustively verify the 6m = 2m + 4m element counts.
        if k == 16:
            prim_count = 0
            for b in range(1, p):
                if (pow(b, (p - 1) // 2, p) == p - 1 and
                        pow(b, (p - 1) // 3, p) != 1):
                    prim_count += 1
            if prim_count != 2 * m:
                fail("exhaustive primitive element count mismatch")
            sixth_powers = {pow(y, 6, p) for y in range(1, p)}
            if len(sixth_powers) != m:
                fail("exhaustive sixth-power image size mismatch")

        # --- exact class-to-trace bijection using deterministic point tests ---
        mapping = []
        for i, b in enumerate(class_reps):
            pts = [find_point(p, b, 1), find_point(p, b, 2), find_point(p, b, 3)]
            passed = [j for j, o in enumerate(orders)
                      if all(ec_mul(o, P, p) is None for P in pts)]
            if len(passed) != 1:
                fail(f"trace identification not unique for p={p} class={i}: {passed}")
            j = passed[0]
            # For prime N: nonzero P with [N]P=O and N prime certifies N | #E;
            # Hasse plus N > 4*sqrt(p) forces #E = N.  Verify Hasse interval.
            N = orders[j]
            if abs(N - (p + 1)) > 2 * math.isqrt(p) + 2:
                fail("Hasse interval violated")
            if is_prime(N):
                if not (4 * math.isqrt(p) + 4 < N):
                    fail("prime order not large enough for Hasse uniqueness")
                if ec_mul(N, pts[0], p) is not None:
                    fail("prime order certificate failed")
            mapping.append(j)

        if sorted(mapping) != list(range(6)):
            fail(f"class-to-trace map not a bijection for p={p}")

        # --- census prime-order classes ---
        pclasses = []
        for i in range(6):
            b = class_reps[i]
            N = orders[mapping[i]]
            isp = is_prime(N)
            total_curves += 1
            if isp:
                prime_curves += 1
                pclasses.append(i)
                class_prime_counts[i] += 1
                if primitive_class[i]:
                    prime_in_primitive += 1
                else:
                    prime_in_nonprimitive += 1
            rows.append({
                "k": k, "c": c, "p": p, "class": i, "b": b,
                "trace": traces[mapping[i]], "order": N,
                "prime_order": isp, "primitive_class": primitive_class[i],
            })
            print(f"class k={k} p={p} i={i} b={b} trace={traces[mapping[i]]} "
                  f"order={N} prime={isp} primitive={primitive_class[i]}")

        if any(not primitive_class[i] for i in pclasses):
            fail(f"prime-order curve outside primitive classes for p={p}")

        # --- G6 free action and psi_u DLP transfer on prime-order curves ---
        for i in pclasses:
            b = class_reps[i]
            N = orders[mapping[i]]
            P = find_point(p, b, 1)
            if ec_mul(N, P, p) is not None or P is None:
                fail("generator order check failed")
            # sample / exhaustive free-orbit checks
            if k == 16:
                Q = P
                for _ in range(1, N):
                    orb = orbit_g6(Q, beta, p)
                    if len(set(orb)) != 6 or any(not on_curve(X, b, p) for X in orb):
                        fail("exhaustive G6 orbit failure")
                    total_orbits_checked += 1
                    Q = ec_add(Q, P, p)
                if Q is not None:
                    fail("group traversal did not return to O")
            else:
                for _ in range(60):
                    nn = rng.randrange(1, N)
                    Q = ec_mul(nn, P, p)
                    orb = orbit_g6(Q, beta, p)
                    if len(set(orb)) != 6 or any(not on_curve(X, b, p) for X in orb):
                        fail("sampled G6 orbit failure")
                    # phi is the third power of the orbit generator within G6
                    phiQ = ((beta * Q[0]) % p, Q[1])
                    if phiQ not in orb or (Q[0], (-Q[1]) % p) not in orb:
                        fail("orbit does not contain -P and phi(P)")
                    total_orbits_checked += 1

            # psi_u DLP transfer tests on E_b -> E_{b'}, b' = u^6 b
            u = g
            u2 = (u * u) % p
            u3 = (u2 * u) % p
            uinv = pow(u, p - 2, p)
            b2 = (pow(u, 6, p) * b) % p
            if b2 == b:
                fail("rescaling did not change b")
            if not is_prime(N):
                fail("non-prime curve in transfer block")
            cases = []
            for _ in range(10):
                nn = rng.randrange(1, N)
                Q = ec_mul(nn, P, p)
                P2 = ((u2 * P[0]) % p, (u3 * P[1]) % p)
                Q2 = ((u2 * Q[0]) % p, (u3 * Q[1]) % p)
                if not (on_curve(P2, b2, p) and on_curve(Q2, b2, p)):
                    fail("psi_u image not on target curve")
                if ec_mul(N, P2, p) is not None:
                    fail("target order mismatch")
                if ec_mul(nn, P2, p) != Q2:
                    fail("psi_u DLP transfer identity failed")
                # inverse transfer
                P3 = ((uinv * uinv % p * P2[0]) % p, (pow(uinv, 3, p) * P2[1]) % p)
                if P3 != P:
                    fail("inverse psi_u failed")
                cases.append(nn)
            dstats[k] = dstats.get(k, 0) + len(cases)

        # --- cost baseline against calibrated sqrt(6) order-6 rho ---
        for i in pclasses:
            N = orders[mapping[i]]
            T6 = math.sqrt(math.pi * (N - 1) / 12.0)
            Tgen = math.sqrt(math.pi * N / 2.0)
            ratio = Tgen / T6
            print(f"  cost k={k} r={N}: generic_rho={Tgen:.3f} order6_rho={T6:.3f} "
                  f"ratio={ratio:.6f} sqrt6={math.sqrt(6):.6f}")

    if prime_curves != prime_in_primitive or prime_in_nonprimitive != 0:
        fail("prime-order forcing census violated")
    if total_curves != 30:
        fail("expected 30 curves (6 classes x 5 primes)")
    if not all(class_prime_counts[i] == 0 for i in (0, 2, 3, 4)):
        fail("nonprimitive class contains a prime-order curve")

    print("SUMMARY")
    print(f"total_curves={total_curves} prime_order_curves={prime_curves}")
    print(f"prime_order_in_primitive_classes={prime_in_primitive} "
          f"({100.0 * prime_in_primitive / prime_curves:.1f}%)")
    print(f"prime_order_in_nonprimitive_classes={prime_in_nonprimitive} "
          f"({100.0 * prime_in_nonprimitive / prime_curves:.1f}%)")
    print(f"class_prime_counts={class_prime_counts} (classes 1,5 primitive)")
    print(f"orbits_checked={total_orbits_checked} dlp_transfer_cases={sum(dstats.values())}")
    print(f"exhaustive_k16_primitive_count=2m=21840 nonprimitive_count=4m=43680 "
          f"sixth_power_image=m=10920")
    print("cost_conclusion=psi_u is an O(1)-field-operations isomorphism preserving r; "
          "order-6 quotient expected steps sqrt(pi*(r-1)/12) give only the "
          "calibrated constant sqrt(6) speedup over generic rho, no o(sqrt(r)) gain")
    print(json.dumps({"ok": True}))


if __name__ == "__main__":
    main()
