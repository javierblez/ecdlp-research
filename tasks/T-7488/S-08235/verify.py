"""T-7488 verifier: Pohlig-Hellman + CRT on 20 smooth-order synthetic curves.

Construction: j=0 curves E: y^2 = x^3 + b over F_p with p = 2 (mod 3), so
x -> x^3 is a bijection on F_p and #E(F_p) = p + 1 exactly. We prescribe a
B-smooth N (all prime factors <= 2^14, 2^28 <= N <= 2^40, 6 | N) such that
p = N - 1 is prime (hence p = 2 mod 3). A point P of exact order N is found
and certified by checking (N/q)*P != O for every prime q | N. Then a random
k in [1, N) is chosen, Q = k*P, and k is recovered by genuine prime-power
Pohlig-Hellman digit lifting per q^e || N plus CRT. Exact check k*P == Q.
Pure stdlib, deterministic seed.
"""
import json
import random
from math import gcd, isqrt

SEED = 7488
rng = random.Random(SEED)


def is_prime(n):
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
        if x in (1, n - 1):
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def small_primes(limit=1 << 14):
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for i in range(2, isqrt(limit) + 1):
        if sieve[i]:
            sieve[i * i :: i] = b"\x00" * len(sieve[i * i :: i])
    return [i for i in range(limit + 1) if sieve[i]]


PRIMES = small_primes()


def smooth_N(target_bits):
    """Random smooth N near 2^target_bits, 6 | N, prime factors <= 2^14,
    with p = N - 1 prime. Returns (N, factorization dict)."""
    while True:
        fac = {2: rng.randint(2, 6), 3: rng.randint(1, 4)}
        N = 2 ** fac[2] * 3 ** fac[3]
        while N.bit_length() < target_bits:
            remaining = target_bits - N.bit_length()
            # pick a prime whose size roughly fills the remaining bits
            cap = 1 << min(14, remaining + 1)
            pool = [q for q in PRIMES[2:] if q <= cap and q not in fac]
            if not pool:
                break
            q = rng.choice(pool)
            e = 1
            while rng.random() < 0.3 and N * q ** (e + 1) <= (1 << 40):
                e += 1
            if (N * q ** e).bit_length() > 40:
                continue
            fac[q] = e
            N *= q ** e
        if not (1 << 28) <= N <= (1 << 40):
            continue
        if is_prime(N - 1):
            return N, fac


# --- EC arithmetic on y^2 = x^3 + b over F_p, point = (x, y) or None ---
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
        lam = 3 * x1 * x1 * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow(x2 - x1, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)


def ec_mul(n, P, p):
    R = None
    while n:
        if n & 1:
            R = ec_add(R, P, p)
        P = ec_add(P, P, p)
        n >>= 1
    return R


def ec_neg(P, p):
    return None if P is None else (P[0], (-P[1]) % p)


def sqrt_mod(a, p):
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(a, (p + 1) // 4, p)
    # Tonelli-Shanks
    q, s = p - 1, 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m, c, t, r = s, pow(z, q, p), pow(a, q, p), pow(a, (q + 1) // 2, p)
    while t != 1:
        i, tt = 1, t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        m, c, t, r = i, b * b % p, t * b * b % p, r * b % p
    return r


def find_generator(p, b, N, fac):
    for _ in range(500):
        x = rng.randrange(p)
        y = sqrt_mod((pow(x, 3, p) + b) % p, p)
        if y is None:
            continue
        P = (x, y)
        if ec_mul(N, P, p) is not None:
            continue  # cannot happen if #E = N; guard anyway
        if all(ec_mul(N // q, P, p) is not None for q in fac):
            return P
    return None


def dlog_prime_power(P, Q, p, N, q, e):
    """Recover k mod q^e given Q = k*P, ord(P) = N, q^e || N, by digit lifting."""
    qe = q ** e
    m = N // qe
    P0 = ec_mul(m, P, p)          # order q^e
    Q0 = ec_mul(m, Q, p)          # = k * P0
    gamma = ec_mul(q ** (e - 1), P0, p)  # order q
    table = {}
    cur = None
    for d in range(q):
        table[cur] = d
        cur = ec_add(cur, gamma, p)
    k_partial = 0
    for j in range(e):
        # residual digit: q^(e-1-j) * (Q0 - k_partial*P0) = d_j * gamma
        resid = ec_add(Q0, ec_neg(ec_mul(k_partial, P0, p), p), p)
        probe = ec_mul(q ** (e - 1 - j), resid, p)
        d = table[probe]
        k_partial += d * q ** j
    assert ec_mul(k_partial, P0, p) == Q0
    return k_partial


def crt(residues, moduli):
    x, M = 0, 1
    for r, m in zip(residues, moduli):
        assert gcd(M, m) == 1
        t = ((r - x) * pow(M, -1, m)) % m
        x += M * t
        M *= m
    return x % M


def main():
    cases = []
    solved = 0
    for i in range(20):
        target_bits = 28 + (i * 12) // 19  # spread 28..40 bits
        while True:
            N, fac = smooth_N(target_bits)
            p = N - 1
            assert p % 3 == 2 and is_prime(p)
            b = rng.choice([1, 2, 3, 5, 7, 11])
            P = find_generator(p, b, N, fac)
            if P is not None:
                break
        k = rng.randrange(1, N)
        Q = ec_mul(k, P, p)
        residues, moduli = [], []
        for q, e in sorted(fac.items()):
            residues.append(dlog_prime_power(P, Q, p, N, q, e))
            moduli.append(q ** e)
            assert residues[-1] == k % (q ** e)
        k_rec = crt(residues, moduli)
        ok = (k_rec == k) and (ec_mul(k_rec, P, p) == Q)
        solved += ok
        cases.append({
            "i": i, "p": p, "b": b, "N": N, "N_bits": N.bit_length(),
            "factorization": {str(q): e for q, e in sorted(fac.items())},
            "q_max": max(fac), "P": list(P), "k": k, "k_recovered": k_rec,
            "exact": bool(ok),
        })
    result = {
        "ok": solved == 20,
        "task": "T-7488",
        "seed": SEED,
        "curves": 20,
        "solved": solved,
        "all_exact_kP_eq_Q": solved == 20,
        "N_bits_min": min(c["N_bits"] for c in cases),
        "N_bits_max": max(c["N_bits"] for c in cases),
        "q_max_overall": max(c["q_max"] for c in cases),
        "cases": cases,
    }
    print(json.dumps(result))


if __name__ == "__main__":
    main()
