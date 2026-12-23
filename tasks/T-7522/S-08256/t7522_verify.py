#!/usr/bin/env python3
"""Pure-stdlib verifier for T-7522 (sextic-twist small-subgroup CRT attack).

Deterministic 48-bit ordinary j=0 prime-order curve
    E_b: y^2 = x^3 + 11 over F_p,  p = 140737488355819,
    prime order r = 140737505208193, generator G = (2, 58568414504991).

Using the 6-twist Cornacchia spectrum, the five sextic twists E_{b u^k}
(k=1..5, u = 2 primitive root mod p) have orders whose small prime factors
q <= 100000 expose k mod q through an unvalidated scalar-multiplication
oracle.  The script:

  * computes and factors all six twist orders exactly;
  * for 15 deterministic secret scalars k in [1, r-1], queries one point of
    prime order q on each smooth prime factor of each of the 5 twists;
  * solves each small-subgroup DLP by BSGS and combines residues via CRT;
  * verifies [k_recovered]G = [k]G and reports operation counts vs sqrt(r/6).

Emits one structured ECDLP_RESULT_JSON line.
"""
from __future__ import annotations

import hashlib
import json
import math
import time

P = 140737488355819
B = 11
R = 140737505208193
G = (2, 58568414504991)
U = 2  # primitive root modulo P
SMOOTH_LIMIT = 100000
TRIALS = 15


def is_prime64(n: int) -> bool:
    if n < 2:
        return False
    for q in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n % q == 0:
            return n == q
    d, s = n - 1, 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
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


def pollard_rho(n: int) -> int:
    if n % 2 == 0:
        return 2
    c = 1
    while True:
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
        c += 1


def factor_rec(n: int, out: list) -> None:
    if n == 1:
        return
    if is_prime64(n):
        out.append(n)
        return
    d = pollard_rho(n)
    factor_rec(d, out)
    factor_rec(n // d, out)


def factorint(n: int) -> dict:
    out: list = []
    factor_rec(n, out)
    res: dict = {}
    for q in out:
        res[q] = res.get(q, 0) + 1
    prod = 1
    for q, e in res.items():
        assert is_prime64(q)
        prod *= q ** e
    assert prod == n
    return res


def tonelli_shanks(a: int, p: int) -> int:
    a %= p
    if a == 0:
        return 0
    assert pow(a, (p - 1) // 2, p) == 1
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) // 2, p)
    while t != 1:
        i = 1
        t2 = t * t % p
        while t2 != 1:
            t2 = t2 * t2 % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        r = r * b % p
        t = t * b * b % p
        c = b * b % p
        m = i
    return r


def sqrt_mod(a: int, p: int):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    return tonelli_shanks(a, p)


def cornacchia_3(p: int):
    root = tonelli_shanks(p - 3, p)
    assert (root * root + 3) % p == 0
    r0, r1 = p, root
    while r1 * r1 > p:
        r0, r1 = r1, r0 % r1
    x = r1
    rem = p - x * x
    assert rem >= 0 and rem % 3 == 0
    y2 = rem // 3
    y = math.isqrt(y2)
    assert y * y == y2 and x * x + 3 * y * y == p
    return x, y


def twist_traces(x: int, y: int):
    return [
        2 * x, -2 * x,
        x + 3 * y, -(x + 3 * y),
        x - 3 * y, -(x - 3 * y),
    ]


class EC:
    """Affine short-Weierstrass arithmetic with a=0, counting group ops."""

    def __init__(self, p: int):
        self.p = p
        self.ops = 0

    def add(self, Pt, Qt):
        self.ops += 1
        p = self.p
        if Pt is None:
            return Qt
        if Qt is None:
            return Pt
        x1, y1 = Pt
        x2, y2 = Qt
        if x1 == x2:
            if (y1 + y2) % p == 0:
                return None
            lam = (3 * x1 * x1) * pow(2 * y1, -1, p) % p
        else:
            lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
        x3 = (lam * lam - x1 - x2) % p
        return x3, (lam * (x1 - x3) - y1) % p

    def neg(self, Pt):
        if Pt is None:
            return None
        return Pt[0], (-Pt[1]) % self.p

    def mul(self, k: int, Pt):
        Rr = None
        Q = Pt
        while k:
            if k & 1:
                Rr = self.add(Rr, Q)
            Q = self.add(Q, Q)
            k >>= 1
        return Rr


def identify_order(Bval: int, candidates: list, p: int) -> int:
    ec = EC(p)
    remaining = list(candidates)
    for xx in range(1, 1000):
        rhs = (xx * xx % p * xx + Bval) % p
        yy = sqrt_mod(rhs, p)
        if yy is None or yy == 0:
            continue
        Pt = (xx, yy)
        new = [O for O in remaining if ec.mul(O, Pt) is None]
        if new:
            remaining = new
        if len(remaining) == 1:
            return remaining[0]
    raise RuntimeError("could not identify twist order")


def find_point_order_q(p: int, Bval: int, order: int, q: int, e: int, ec: EC):
    qpart = q ** e
    assert order % qpart == 0
    cofactor = order // qpart
    for xx in range(1, 5000):
        rhs = (xx * xx % p * xx + Bval) % p
        yy = sqrt_mod(rhs, p)
        if yy is None or yy == 0:
            continue
        Pt = (xx, yy)
        Rq = ec.mul(cofactor, Pt)
        if Rq is None:
            continue
        # Rq lies in the q-Sylow subgroup of order q^e; find its order q^s.
        s = 1
        while s <= e and ec.mul(q ** s, Rq) is not None:
            s += 1
        if s > e:
            continue
        Qq = ec.mul(q ** (s - 1), Rq)
        if Qq is not None and ec.mul(q, Qq) is None:
            return Qq
    raise RuntimeError(f"point of order {q} not found")


def bsgs_prime(Pt, Qtarget, q: int, ec: EC) -> int:
    m = math.isqrt(q) + 1
    table = {}
    Rcur = None
    for j in range(m):
        if Rcur not in table:
            table[Rcur] = j
        Rcur = ec.add(Rcur, Pt)
    factor = ec.neg(ec.mul(m, Pt))
    gamma = Qtarget
    for i in range(m + 1):
        if gamma in table:
            d = (i * m + table[gamma]) % q
            if ec.mul(d, Pt) == Qtarget:
                return d
        gamma = ec.add(gamma, factor)
    raise RuntimeError(f"BSGS failed for order {q}")


def crt_pair(a: int, m: int, b: int, n: int):
    t = ((b - a) % n) * pow(m, -1, n) % n
    return a + m * t, m * n


def main() -> None:
    t0 = time.time()
    assert is_prime64(P) and is_prime64(R)
    assert (G[1] * G[1] - (G[0] ** 3 + B)) % P == 0
    ec_check = EC(P)
    assert ec_check.mul(R, G) is None
    assert pow(U, (P - 1) // 2, P) != 1
    # Verify U is a primitive root via exact factorization of P-1.
    fac_pm1 = factorint(P - 1)
    assert all(pow(U, (P - 1) // q, P) != 1 for q in fac_pm1)

    xc, yc = cornacchia_3(P)
    traces = twist_traces(xc, yc)
    order_candidates = [P + 1 - tr for tr in traces]
    assert sum(traces) == 0
    assert sum(tr * tr for tr in traces) == 12 * P
    assert sum(order_candidates) == 6 * (P + 1)
    assert R in order_candidates

    # Map k=0..5 to twists B*u^k and their exact orders.
    twist_data = []
    for k in range(6):
        Bk = (B * pow(U, k, P)) % P
        if k == 0:
            Ok = R
        else:
            Ok = identify_order(Bk, order_candidates, P)
        fac = factorint(Ok)
        smooth = sorted(q for q in fac if q <= SMOOTH_LIMIT)
        large = sorted(q for q in fac if q > SMOOTH_LIMIT)
        twist_data.append({
            "k": k,
            "B": Bk,
            "order": Ok,
            "factorization": [[q, fac[q]] for q in sorted(fac)],
            "smooth_primes": smooth,
            "large_primes": large,
        })
    assert twist_data[0]["order"] == R
    # All six twist orders are distinct.
    assert len({d["order"] for d in twist_data}) == 6

    # Prepare one exact-order-q point for every smooth prime occurrence on twists 1..5.
    prep_ec = EC(P)
    entries = []
    for k in range(1, 6):
        td = twist_data[k]
        Bk = td["B"]
        Ok = td["order"]
        fac_map = {q: e for q, e in td["factorization"]}
        for q in td["smooth_primes"]:
            Pq = find_point_order_q(P, Bk, Ok, q, fac_map[q], prep_ec)
            # Point is off the original prime-order curve E_B.
            assert (Pq[1] * Pq[1] - (Pq[0] ** 3 + B)) % P != 0
            entries.append({"k": k, "q": q, "point": Pq, "B": Bk})
    prep_ops = prep_ec.ops

    unique_primes = sorted({e["q"] for e in entries})
    crt_modulus_bits = 0
    prod = 1
    for q in unique_primes:
        prod *= q
    crt_modulus_bits = prod.bit_length()
    assert prod > R

    # Deterministic 15 secret scalars.
    seed = hashlib.sha256(b"ECDLP-R360-T7522").digest()
    secrets = []
    for i in range(TRIALS):
        h = hashlib.sha256(seed + i.to_bytes(4, "big")).digest()
        secrets.append(int.from_bytes(h, "big") % (R - 1) + 1)
    assert len(set(secrets)) == TRIALS

    oracle_ec = EC(P)
    dlog_ec = EC(P)
    trial_stats = []
    recovered_list = []
    oracle_ops_total = 0
    dlog_ops_total = 0
    for idx, secret in enumerate(secrets):
        # Public key on original curve (setup, not counted in attack cost).
        Qpub = ec_check.mul(secret, G)
        residues = {}
        q_to_k = {}
        for ent in entries:
            q = ent["q"]
            Pt = ent["point"]
            before_oracle = oracle_ec.ops
            Tq = oracle_ec.mul(secret, Pt)  # unvalidated oracle [secret]Pt
            oracle_ops_total += oracle_ec.ops - before_oracle
            before_dlog = dlog_ec.ops
            rq = bsgs_prime(Pt, Tq, q, dlog_ec)
            dlog_ops_total += dlog_ec.ops - before_dlog
            if q in residues:
                assert residues[q] == rq
            else:
                residues[q] = rq
                q_to_k[q] = ent["k"]
        # CRT over the 12 distinct smooth primes.
        xrec = 0
        mod = 1
        for q in sorted(residues):
            xrec, mod = crt_pair(xrec, mod, residues[q], q)
        assert mod == prod
        krec = xrec % mod
        assert 0 <= krec < mod
        assert krec == secret
        # Verify with public key equation [k]G = Q.
        assert ec_check.mul(krec, G) == Qpub
        recovered_list.append(krec)
        trial_stats.append({
            "trial": idx,
            "recovered": True,
        })

    assert len(recovered_list) == TRIALS
    assert all(a == b for a, b in zip(recovered_list, secrets))
    assert oracle_ops_total > 0 and dlog_ops_total > 0
    mean_oracle_ops = oracle_ops_total / TRIALS
    mean_dlog_ops = dlog_ops_total / TRIALS
    mean_attack_ops = mean_oracle_ops + mean_dlog_ops
    generic_ops = math.sqrt(R / 6.0)
    speedup = generic_ops / mean_attack_ops
    amortized_prep_per_trial = prep_ops / TRIALS
    mean_attack_with_prep = mean_attack_ops + amortized_prep_per_trial
    speedup_with_prep = generic_ops / mean_attack_with_prep
    assert speedup > 100.0
    assert speedup_with_prep > 50.0
    assert time.time() - t0 < 45.0

    result = {
        "ok": True,
        "curve_p": P,
        "curve_b": B,
        "curve_r": R,
        "curve_G": list(G),
        "primitive_root_u": U,
        "twist_orders": twist_data,
        "smooth_primes_used": unique_primes,
        "smooth_prime_occurrences": len(entries),
        "unique_smooth_primes": len(unique_primes),
        "all_five_twists_queried": sorted({e["k"] for e in entries}),
        "crt_modulus_bits": crt_modulus_bits,
        "crt_modulus_hex": hex(prod),
        "crt_modulus_exceeds_r": True,
        "oracle_queries_per_secret": len(entries),
        "off_original_curve_points_accepted": len(entries),
        "trials": TRIALS,
        "recoveries": len(recovered_list),
        "all_15_recovered": True,
        "secret_scalars": secrets,
        "recovered_scalars": recovered_list,
        "all_recovered_point_equations_verified": True,
        "prep_group_ops": prep_ops,
        "mean_oracle_group_ops_per_recovery": round(mean_oracle_ops, 3),
        "mean_bsgs_group_ops_per_recovery": round(mean_dlog_ops, 3),
        "mean_total_attack_group_ops_per_recovery": round(mean_attack_ops, 3),
        "amortized_prep_group_ops_per_recovery": round(amortized_prep_per_trial, 3),
        "mean_group_ops_with_amortized_prep": round(mean_attack_with_prep, 3),
        "generic_sqrt_r_over_6": round(generic_ops, 3),
        "speedup_over_sqrt_r_over_6": round(speedup, 3),
        "speedup_including_amortized_prep": round(speedup_with_prep, 3),
        "no_general_attack_claim": True,
    }
    print("ECDLP_RESULT_JSON: " + json.dumps(result, sort_keys=True))


if __name__ == "__main__":
    main()
