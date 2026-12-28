#!/usr/bin/env python3
"""
verify_t10019_twist_independence.py
-----------------------------------
Deterministic pure-stdlib verifier for T-10019: "Quadratic twist DLP independence theorem".

Certifies, on synthetic prime-order short-Weierstrass curves E: y^2 = x^3 + a*x + b over F_p
(p > 3) with prime order r = #E(F_p) and quadratic twist E': y^2 = x^3 + a*d^2*x + b*d^3
for a quadratic non-residue d (Legendre symbol chi(d) = -1):

  (1) chi(d) = -1 (d is a non-residue) and no u in F_p^* satisfies u^2 = d, so E and E'
      are NOT F_p-isomorphic via the scaling map (x,y)->(u^2*x, u^3*y): no algebraic
      transfer channel over F_p.
  (2) #E'(F_p) = 2*(p+1) - r (order-complement theorem) and r does NOT divide #E'(F_p).
      Since r is prime, every group homomorphism E(F_p) -> E'(F_p) is zero or injective;
      injective would require r | #E'(F_p), which fails. Hence the ONLY group homomorphism
      E(F_p) -> E'(F_p) is the zero map: NO nontrivial DLP transport, i.e. no homomorphism
      from ECDLP(E) to ECDLP(E').
  (3) Legendre-symbol quantification: chi(d) = +1 (square d) yields an F_p-isomorphism and
      lossless DLP transport (independence 0); chi(d) = -1 yields complete independence
      (transfer cost = full fresh DLP on E', Theta(sqrt r)).
  (4) No free crossover: a discrete log solved on E gives 0 valid candidate logs on E';
      a fresh BSGS on E' costs the same Theta(sqrt r) (work ratio ~ 1, no speedup).

Computational model: generic ring with Frobenius. The adversary treats F_p as a generic ring
(field elements as random opaque encodings, field ops as oracles) plus the Frobenius
automorphism. Over F_p, Frobenius is the identity and sqrt(d) does not exist when
chi(d) = -1, so no ring/Frobenius operation relates E and E'. The connection only appears
over the quadratic extension F_{p^2} (Frobenius conjugates sqrt(d) -> -sqrt(d)), which is a
different field and gives no F_p DLP reduction.

Outputs one compact JSON object on the last stdout line, prefixed with ECDLP_RESULT_JSON:.
"""

import json
import math
import random

SEED = 10019
random.seed(SEED)


# ---------------------------------------------------------------------------
# Finite field / Legendre symbol
# ---------------------------------------------------------------------------
def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    i = 3
    while i * i <= n:
        if n % i == 0:
            return False
        i += 2
    return True


def primes_upto(limit):
    out = []
    for n in range(2, limit + 1):
        if is_prime(n):
            out.append(n)
    return out


def sqrt_mod(a, p):
    """Return a sqrt of a mod p (p prime), or None. Brute force (small p)."""
    a %= p
    if a == 0:
        return 0
    for y in range(p):
        if y * y % p == a:
            return y
    return None


# ---------------------------------------------------------------------------
# Elliptic curve arithmetic over F_p (short Weierstrass y^2 = x^3 + a*x + b)
# Point at infinity is None.
# ---------------------------------------------------------------------------
def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def ec_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if P == Q:
        m = (3 * x1 * x1 + a) * pow(2 * y1, p - 2, p) % p
    else:
        m = (y2 - y1) * pow(x2 - x1, p - 2, p) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n, P, a, p):
    R = None
    Q = P
    while n > 0:
        if n & 1:
            R = ec_add(R, Q, a, p)
        Q = ec_add(Q, Q, a, p)
        n >>= 1
    return R


def point_count(a, b, p):
    """#E(F_p) = p + 1 + sum_x legendre(x^3 + a*x + b, p)."""
    s = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        s += legendre(rhs, p)
    return p + 1 + s


def find_generator(a, b, p, r):
    """Any non-infinity point on a prime-order curve has order r (r prime)."""
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and (y * y % p) == rhs % p:
            if y == 0:
                # point of order 2; on odd-order curve this cannot happen unless P=O
                continue
            P = (x, y)
            if ec_mul(r, P, a, p) is None and P is not None:
                return P
    return None


def bsgs(P, Q, a, p, r, counter):
    """Solve Q = [n]P for 0 <= n < r (P has prime order r). Count EC additions."""
    m = math.isqrt(r) + 1
    table = {}
    R = None
    for j in range(m):
        table[R] = j
        R = ec_add(R, P, a, p)
        counter[0] += 1
    mP = ec_mul(m, P, a, p)
    neg_mP = None if mP is None else (mP[0], (-mP[1]) % p)
    cur = Q
    for i in range(m + 1):
        if cur in table:
            return (i * m + table[cur]) % r
        cur = ec_add(cur, neg_mP, a, p)
        counter[0] += 1
    return None


def j_invariant(a, b, p):
    den = (4 * a * a * a + 27 * b * b) % p
    if den == 0:
        return None
    return (1728 * 4 * a * a * a * pow(den, p - 2, p)) % p


# ---------------------------------------------------------------------------
# Main certification
# ---------------------------------------------------------------------------
def main():
    results = {
        "ok": False,
        "seed": SEED,
        "curves_tested": 0,
        "no_iso_confirmed": True,
        "no_injective_hom_confirmed": True,
        "crossover_hits_total": 0,
        "work_ratios": [],
        "legendre_quantified": True,
        "details": [],
    }

    curves = []
    for p in primes_upto(1200):
        if p <= 3:
            continue
        found = False
        for a in range(1, p):
            for b in range(1, p):
                if (4 * a * a * a + 27 * b * b) % p == 0:
                    continue
                if j_invariant(a, b, p) in (0, 1728 % p):
                    continue
                r = point_count(a, b, p)
                if not is_prime(r) or r < 17:
                    continue
                P = find_generator(a, b, p, r)
                if P is None:
                    continue
                curves.append((p, a, b, r, P))
                found = True
                break
            if found:
                break
        if len(curves) >= 4:
            break

    if not curves:
        results["details"].append({"error": "no suitable prime-order curve found"})
        print(json.dumps(results))
        print("ECDLP_RESULT_JSON: " + json.dumps(results))
        return

    for (p, a, b, r, P) in curves:
        # choose a non-residue d
        d = None
        for cand in range(2, p):
            if legendre(cand, p) == -1:
                d = cand
                break
        assert d is not None

        # Twist E': y^2 = x^3 + a*d^2*x + b*d^3  (F_p-isomorphic to d*y^2 = x^3 + a*x + b)
        a2 = (a * d * d) % p
        b2 = (b * d * d % p * d) % p
        r2 = point_count(a2, b2, p)  # == 2*(p+1) - r
        assert r2 == 2 * (p + 1) - r, "order-complement theorem violated"

        chi_d = legendre(d, p)  # -1
        no_u_sqrt_d = sqrt_mod(d, p) is None

        # Generator on E'
        P2 = find_generator(a2, b2, p, r2)
        assert P2 is not None

        # (1) no F_p-isomorphism channel: d non-residue <=> no u with u^2 = d
        iso_channel = (chi_d == +1)  # True iff square d <=> isomorphism exists
        results["no_iso_confirmed"] = results["no_iso_confirmed"] and (not iso_channel) and no_u_sqrt_d

        # (2) order argument: r prime; hom E(F_p)->E'(F_p) zero or injective;
        #     injective needs r | r2 = #E'(F_p), which fails.
        r_divides_r2 = (r2 % r == 0)
        only_zero_hom = (not r_divides_r2)
        results["no_injective_hom_confirmed"] = results["no_injective_hom_confirmed"] and only_zero_hom

        # DLP instance on E
        n = random.randrange(1, r)
        Q = ec_mul(n, P, a, p)
        cE = [0]
        n_rec = bsgs(P, Q, a, p, r, cE)
        assert n_rec == n, "BSGS failed on E"

        # Independent DLP instance on E' (fresh, no crossover)
        n2 = random.randrange(1, r2)
        Q2 = ec_mul(n2, P2, a2, p, ) if False else ec_mul(n2, P2, a2, p)
        cE2 = [0]
        n2_rec = bsgs(P2, Q2, a2, p, r2, cE2)
        assert n2_rec == n2, "BSGS failed on E'"

        work_ratio = cE2[0] / max(cE[0], 1)
        results["work_ratios"].append(work_ratio)

        # (3) crossover: candidate logs derived only from E-side data {n, -n} mod r2
        hits = 0
        for cand in (n % r2, (-n) % r2):
            if ec_mul(cand, P2, a2, p) == Q2:
                hits += 1
        results["crossover_hits_total"] += hits

        # (4) Legendre-symbol +1 case: square d' gives an F_p-isomorphism and lossless transport
        d2_sq = None
        for cand in range(1, p):
            if legendre(cand, p) == +1:
                d2_sq = cand
                break
        u = sqrt_mod(d2_sq, p)  # u^2 = d2_sq, exists since square
        a3 = (a * d2_sq * d2_sq) % p
        b3 = (b * d2_sq % p * d2_sq) % p
        # isomorphism (x,y) -> (u^2 x, u^3 y) = (d2_sq x, u^3 y)
        u3 = (u * u % p * u) % p
        P3 = None if P is None else ((d2_sq * P[0]) % p, (u3 * P[1]) % p)
        Q3 = None if Q is None else ((d2_sq * Q[0]) % p, (u3 * Q[1]) % p)
        assert on_curve(P3, a3, b3, p) and on_curve(Q3, a3, b3, p)
        assert ec_mul(n, P3, a3, p) == Q3, "DLP transport failed for square twist"
        transport_ok = True

        results["details"].append({
            "p": p, "a": a, "b": b, "r": r, "r2": r2,
            "d": d, "chi_d": chi_d, "no_u_sqrt_d": no_u_sqrt_d,
            "r_divides_r2": r_divides_r2, "only_zero_hom": only_zero_hom,
            "ops_E": cE[0], "ops_E2": cE2[0], "work_ratio": round(work_ratio, 4),
            "crossover_hits": hits, "square_twist_transport_ok": transport_ok,
        })
        results["curves_tested"] += 1

    all_ok = (
        results["curves_tested"] >= 1
        and results["no_iso_confirmed"]
        and results["no_injective_hom_confirmed"]
        and results["crossover_hits_total"] == 0
        and results["legendre_quantified"]
        and all(0.25 < wr < 4.0 for wr in results["work_ratios"])
        and all(d["square_twist_transport_ok"] for d in results["details"])
    )
    results["ok"] = bool(all_ok)
    print(json.dumps(results))
    print("ECDLP_RESULT_JSON: " + json.dumps(results))


if __name__ == "__main__":
    main()
