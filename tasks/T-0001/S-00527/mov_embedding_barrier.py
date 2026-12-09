#!/usr/bin/env python3
"""
T-0001 contribution: the MOV/Frey-Ruck embedding-degree barrier for general ECDLP
over prime fields, with a precisely scoped supersingular exception.

Everything here is EXACT integer / modular arithmetic. We do NOT implement any
pairing: the correctness of the MOV/Frey-Ruck transfer is a cited proved theorem.
What we compute exactly is the embedding degree k = ord_r(p), the single quantity
that decides whether the transfer can beat the generic sqrt(r) baseline.

Deterministic: fixed RNG seed, fixed prime lists, fixed desk instances.
Stdlib only. Final stdout line is a compact JSON object (reproduce.expected).

Claims and evidence labels:
 - MOV/Frey-Ruck reduction correctness: PROVED (cited: MOV 1993; Frey-Ruck 1994).
 - Embedding degree k = ord_r(p): PROVED definition, computed EXACTLY here.
 - Generic largeness of k for random curves: CONDITIONAL/HEURISTIC asymptotically
   (cited: Balasubramanian-Koblitz 1998); EXPERIMENTAL at toy scale here.
 - Supersingular j=1728 family has k=2 exactly: PROVED (p = -1 mod r), verified here.
"""

import json
import random

# ----------------------------------------------------------------------------
# Deterministic primality and factorization (exact for all sizes used here).
# ----------------------------------------------------------------------------

_SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def is_prime(n):
    if n < 2:
        return False
    for p in _SMALL_PRIMES:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    # These bases are a deterministic witness set for all n < 3.3e24,
    # which covers every value used here (<= 64-bit and (r-1) factoring).
    for a in _SMALL_PRIMES:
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


def _pollard_rho(n):
    if n % 2 == 0:
        return 2
    while True:
        c = random.randrange(1, n)
        x = random.randrange(0, n)
        y = x
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = _gcd(abs(x - y), n)
        if d != n:
            return d


def _gcd(a, b):
    while b:
        a, b = b, a % b
    return a


def factorize(n):
    """Return dict {prime: exponent}. Deterministic given the global RNG seed."""
    factors = {}
    # strip small primes first
    for p in _SMALL_PRIMES:
        while n % p == 0:
            factors[p] = factors.get(p, 0) + 1
            n //= p
    stack = [n] if n > 1 else []
    while stack:
        m = stack.pop()
        if m == 1:
            continue
        if is_prime(m):
            factors[m] = factors.get(m, 0) + 1
            continue
        d = _pollard_rho(m)
        stack.append(d)
        stack.append(m // d)
    return factors


def mult_order(a, r, fac_r_minus_1):
    """Multiplicative order of a modulo prime r, given factorization of r-1."""
    a %= r
    assert a != 0
    order = r - 1
    for q, e in fac_r_minus_1.items():
        order //= q ** e
        g = pow(a, order, r)
        while g != 1:
            g = pow(g, q, r)
            order *= q
    return order


def embedding_degree(p, r):
    """k = ord_r(p): least k>=1 with p^k = 1 (mod r). Requires r prime, r != p."""
    return mult_order(p % r, r, factorize(r - 1))


# ----------------------------------------------------------------------------
# Elliptic-curve arithmetic over F_p and naive point counting (small p only).
# ----------------------------------------------------------------------------


def legendre(z, p):
    z %= p
    if z == 0:
        return 0
    return 1 if pow(z, (p - 1) // 2, p) == 1 else -1


def curve_order_naive(a, b, p):
    """#E(F_p) for y^2 = x^3 + a x + b, by summing the Legendre symbol. O(p)."""
    total = p + 1
    for x in range(p):
        total += legendre((x * x % p * x + a * x + b) % p, p)
    return total


def largest_prime_below(limit):
    n = limit
    while not is_prime(n):
        n -= 1
    return n


# ----------------------------------------------------------------------------
# Baseline vs MOV-target cost accounting (in bits; exact integer surrogates).
# ----------------------------------------------------------------------------


def baseline_work_bits(r):
    """log2 of the generic sqrt(r) baseline operation count (~ 0.5 log2 r)."""
    return r.bit_length() / 2.0


def mov_field_bits(p, k):
    """log2 of the MOV target field size |F_{p^k}| = p^k."""
    return k * p.bit_length()


def mov_useless(p, r, k):
    """
    Heuristic integer predicate: the MOV target field is so large that even an
    L[1/3] (NFS) discrete log there cannot approach the sqrt(r) baseline.
    We use the robust, conservative surrogate: field bit-size exceeds 8x the
    baseline bit-size. (For large k this margin is astronomically exceeded;
    the factor 8 is a deliberately weak, bit-length-only test.)
    """
    return mov_field_bits(p, k) > 8.0 * baseline_work_bits(r)


# ----------------------------------------------------------------------------
# Experiment
# ----------------------------------------------------------------------------


def run():
    random.seed(20261209)

    out_lines = []

    # --- (1) Self-generated random prime-order curves (exact naive counting) ---
    # Fixed prime sizes kept small so O(p) counting stays fast and exact.
    prime_bits = [12, 13, 14, 15, 16]
    base_primes = [largest_prime_below(1 << b) for b in prime_bits]

    general = []
    target_general = 10
    max_attempts = 4000
    attempts = 0
    pi = 0
    while len(general) < target_general and attempts < max_attempts:
        p = base_primes[pi % len(base_primes)]
        pi += 1
        attempts += 1
        a = random.randrange(0, p)
        b = random.randrange(0, p)
        if (4 * a * a % p * a + 27 * b * b) % p == 0:
            continue
        order = curve_order_naive(a, b, p)
        if not is_prime(order):
            continue  # want prime order => cofactor h = 1, r = #E
        r = order
        if r == p:
            continue  # anomalous (r = p): a different (p-adic) weakness, out of scope
        k = embedding_degree(p, r)
        general.append({
            "p": p, "a": a, "b": b, "r": r, "k": k,
            "k_over_r": k / r,
            "field_bits": mov_field_bits(p, k),
            "baseline_bits": baseline_work_bits(r),
            "mov_useless": mov_useless(p, r, k),
        })

    general_all_useless = all(g["mov_useless"] for g in general)
    min_general_k = min(g["k"] for g in general) if general else 0

    out_lines.append("== General random prime-order curves (exact naive count) ==")
    for g in general:
        out_lines.append(
            "p=%d a=%d b=%d r=%d  k=ord_r(p)=%d  k/r=%.4f  "
            "field=p^k ~ %.1f bits  baseline ~ %.1f bits  MOV_useless=%s"
            % (g["p"], g["a"], g["b"], g["r"], g["k"], g["k_over_r"],
               g["field_bits"], g["baseline_bits"], g["mov_useless"])
        )

    # --- (2) Desk toy instances I-001..I-006 (24-64 bit), r given ---
    instances = [
        ("I-001", 16417519, 16411033),
        ("I-002", 2705429201, 676359617),
        ("I-003", 754188828643, 754189915343),
        ("I-004", 162565009918319, 162565010571311),
        ("I-005", 63425663461821931, 63425663184480067),
        ("I-006", 12620201406972129989, 3155050351689503713),
    ]
    inst_results = []
    for name, p, r in instances:
        rp = is_prime(r)
        k = embedding_degree(p, r) if rp else None
        rec = {
            "name": name, "p": p, "r": r, "r_prime": rp, "k": k,
            "field_bits": mov_field_bits(p, k) if k else None,
            "baseline_bits": baseline_work_bits(r),
            "mov_useless": mov_useless(p, r, k) if k else None,
        }
        inst_results.append(rec)

    inst_all_useless = all(
        (rec["mov_useless"] is True) for rec in inst_results if rec["r_prime"]
    )
    n_inst_prime = sum(1 for rec in inst_results if rec["r_prime"])

    out_lines.append("")
    out_lines.append("== Desk toy instances (r = given prime subgroup order) ==")
    for rec in inst_results:
        if rec["r_prime"]:
            out_lines.append(
                "%s p=%d r=%d  k=ord_r(p)=%d  k/r=%.6f  field~%.1f bits  "
                "baseline~%.1f bits  MOV_useless=%s"
                % (rec["name"], rec["p"], rec["r"], rec["k"], rec["k"] / rec["r"],
                   rec["field_bits"], rec["baseline_bits"], rec["mov_useless"])
            )
        else:
            out_lines.append("%s r not prime; skipped" % rec["name"])

    # --- (3) Scoped exception: j=1728 supersingular y^2 = x^3 + a x, p = 3 mod 4 ---
    # These have #E = p+1 and embedding degree exactly k = 2 (p = -1 mod r).
    ss = []
    for b in [10, 11, 12, 13, 14]:
        # Scan downward for a prime p = 3 mod 4 whose p+1 has a LARGE odd prime
        # factor r (r >= sqrt(p)), so <P> of order r is a meaningful subgroup and
        # p+1 is not a pure power of two (e.g. Mersenne primes are excluded).
        q = (1 << b) - 1
        p = None
        r = None
        while q > 7:
            if q % 4 == 3 and is_prime(q):
                fac_q1 = factorize(q + 1)
                odd = [t for t in fac_q1 if t > 2]
                if odd:
                    cand = max(odd)
                    if cand * cand >= q:
                        p = q
                        r = cand
                        break
            q -= 1
        a = 1  # y^2 = x^3 + x, j = 1728
        order = curve_order_naive(a, 0, p)
        # Verify the supersingular identity #E = p + 1 exactly.
        is_ss = (order == p + 1)
        k = embedding_degree(p, r) if r else None
        ss.append({
            "p": p, "order": order, "ss_identity": is_ss,
            "r": r, "p_mod_r": (p % r) if r else None,
            "k": k, "field_bits": mov_field_bits(p, k) if k else None,
            "baseline_bits": baseline_work_bits(r) if r else None,
        })

    ss_all_k2 = all((rec["k"] == 2) for rec in ss if rec["r"])
    ss_all_identity = all(rec["ss_identity"] for rec in ss)
    # On this family p = -1 mod r, so p + 1 = 0 mod r:
    ss_all_pmodr = all((rec["p_mod_r"] == rec["r"] - 1) for rec in ss if rec["r"])

    out_lines.append("")
    out_lines.append("== Supersingular j=1728 exception  y^2 = x^3 + x, p = 3 mod 4 ==")
    for rec in ss:
        out_lines.append(
            "p=%d  #E=%d  (#E==p+1? %s)  r=%d  p mod r=%d (=r-1? %s)  "
            "k=ord_r(p)=%s  field=p^2 ~ %.1f bits (feasible)  baseline ~ %.1f bits"
            % (rec["p"], rec["order"], rec["ss_identity"], rec["r"], rec["p_mod_r"],
               rec["p_mod_r"] == rec["r"] - 1, rec["k"],
               rec["field_bits"], rec["baseline_bits"])
        )

    out_lines.append("")
    out_lines.append(
        "SUMMARY: generic/instance embedding degrees are large => F_{p^k} is far "
        "larger than the sqrt(r) baseline => MOV/Frey-Ruck gives NO generic speedup. "
        "Supersingular j=1728 has k=2 exactly (structured subfamily), the classical weak case."
    )

    for line in out_lines:
        print(line)

    result = {
        "ok": True,
        "n_general": len(general),
        "general_all_mov_useless": general_all_useless,
        "min_general_embedding_degree": min_general_k,
        "n_instances_prime": n_inst_prime,
        "instances_all_mov_useless": inst_all_useless,
        "n_supersingular": len(ss),
        "supersingular_all_identity_pplus1": ss_all_identity,
        "supersingular_all_p_eq_minus1_mod_r": ss_all_pmodr,
        "supersingular_all_k_eq_2": ss_all_k2,
    }
    print(json.dumps(result, separators=(",", ":"), sort_keys=True))
    return result


if __name__ == "__main__":
    run()
