#!/usr/bin/env python3
"""
T-10631: Extend certified j=0 pseudo-Mersenne prime-order census to k=64,68,72

Deterministic stdlib-only script under 90s.
"""

import json
import math
import sys
import random
from typing import Dict, List, Optional, Tuple


# ---------------------------------------------------------------------------
# Fast deterministic Miller-Rabin
# ---------------------------------------------------------------------------

_SMALL_PRIMES = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61, 67, 71, 73, 79, 83, 89, 97]
_MR_BASES_64 = [2, 325, 9375, 28178, 450775, 9780504, 1795265022]
_MR_BASES_72 = [2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37]


def is_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in _SMALL_PRIMES:
        if n % p == 0:
            return n == p
    bases = _MR_BASES_64 if n < (1 << 64) else _MR_BASES_72
    d = n - 1
    s = 0
    while d & 1 == 0:
        d >>= 1
        s += 1
    for a in bases:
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


def sqrt_mod(a: int, p: int) -> Optional[int]:
    """Tonelli-Shanks square root modulo prime p."""
    a %= p
    if a == 0:
        return 0
    if pow(a, (p - 1) >> 1, p) != 1:
        return None
    if p & 3 == 3:
        return pow(a, (p + 1) >> 2, p)
    q = p - 1
    s = 0
    while q & 1 == 0:
        q >>= 1
        s += 1
    z = 2
    while pow(z, (p - 1) >> 1, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(a, q, p)
    r = pow(a, (q + 1) >> 1, p)
    while True:
        if t == 1:
            return r
        i = 1
        temp = (t * t) % p
        while temp != 1:
            temp = (temp * temp) % p
            i += 1
        b_ = pow(c, 1 << (m - i - 1), p)
        m = i
        c = (b_ * b_) % p
        t = (t * c) % p
        r = (r * b_) % p


def factor_distinct(n: int) -> List[int]:
    fs = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            fs.append(d)
            while n % d == 0:
                n //= d
        d = 3 if d == 2 else d + 2
    if n > 1:
        fs.append(n)
    return fs


def pollards_rho(n: int) -> int:
    """Pollard's Rho algorithm for factorization."""
    if n % 2 == 0:
        return 2
    if n % 3 == 0:
        return 3
    import random
    while True:
        c = random.randrange(1, n - 1)
        f = lambda x: (x * x + c) % n
        x, y, d = 2, 2, 1
        while d == 1:
            x = f(x)
            y = f(f(y))
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d


def factorize(n: int) -> List[int]:
    """Return prime factors of n (with multiplicity) using Pollard's Rho."""
    if n == 1:
        return []
    if is_prime(n):
        return [n]
    d = pollards_rho(n)
    return factorize(d) + factorize(n // d)


def get_factor_cofactor_pairs(n: int) -> List[Tuple[int, int]]:
    if n < 4 or is_prime(n):
        return []
    factors = factorize(n)
    distinct = sorted(set(factors))
    return [(f, n // f) for f in distinct if 1 < f < n]


# ---------------------------------------------------------------------------
# Cornacchia for 4p = L^2 + 27M^2
# ---------------------------------------------------------------------------

def cornacchia_4p(p: int) -> Optional[Tuple[int, int]]:
    """Find L, M >= 0 with 4p = L^2 + 27M^2 using Euclidean algorithm."""
    # sqrt(-27) mod p = 3 * sqrt(-3) mod p
    s3 = sqrt_mod(-3 % p, p)
    if s3 is None:
        return None
    sqrt_neg27 = (3 * s3) % p
    
    a, b = p, sqrt_neg27
    limit = 4 * p
    while b * b > limit:
        a, b = b, a % b
    
    L = b
    rem = limit - L * L
    if rem % 27 == 0:
        M2 = rem // 27
        M = math.isqrt(M2)
        if M * M == M2:
            return L, M
    
    # Try other sqrt
    sqrt_neg27 = p - sqrt_neg27
    a, b = p, sqrt_neg27
    while b * b > limit:
        a, b = b, a % b
    L = b
    rem = limit - L * L
    if rem % 27 == 0:
        M2 = rem // 27
        M = math.isqrt(M2)
        if M * M == M2:
            return L, M
    return None


def six_traces(L: int, M: int) -> List[int]:
    return sorted({
        L, -L,
        (L + 9 * M) // 2, -(L + 9 * M) // 2,
        (L - 9 * M) // 2, -(L - 9 * M) // 2
    })


# ---------------------------------------------------------------------------
# Elliptic curve operations
# ---------------------------------------------------------------------------

def ec_add(P: Optional[Tuple[int, int]], Q: Optional[Tuple[int, int]], b: int, p: int) -> Optional[Tuple[int, int]]:
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1 % p, p - 2, p)) % p
    else:
        lam = ((y2 - y1) % p * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(n: int, P: Optional[Tuple[int, int]], b: int, p: int) -> Optional[Tuple[int, int]]:
    R = None; Q = P
    while n:
        if n & 1: R = ec_add(R, Q, b, p)
        Q = ec_add(Q, Q, b, p)
        n >>= 1
    return R


def ec_neg(P: Tuple[int, int], p: int) -> Tuple[int, int]:
    return (P[0], (-P[1]) % p)


def on_curve(P: Tuple[int, int], b: int, p: int) -> bool:
    x, y = P
    return (y * y - (x * x * x + b)) % p == 0


def find_point(b: int, p: int, max_x: int = 500) -> Optional[Tuple[int, int]]:
    for x in range(1, max_x + 1):
        y = sqrt_mod((x * x * x + b) % p, p)
        if y is not None and y != 0:
            P = (x, y)
            if on_curve(P, b, p):
                return P
    return None


# ---------------------------------------------------------------------------
# Sextic twist data
# ---------------------------------------------------------------------------

def get_twist_data(p: int, L: int, M: int) -> List[Dict]:
    res = []
    for t in six_traces(L, M):
        order = p + 1 - t
        res.append({
            "trace": t,
            "order": order,
            "is_prime": is_prime(order),
            "pairs": get_factor_cofactor_pairs(order)
        })
    return res


def find_beta(p: int) -> int:
    s3 = sqrt_mod(-3 % p, p)
    beta = ((-1 + s3) * pow(2, p - 2, p)) % p
    if beta == 1:
        beta = ((-1 - s3) * pow(2, p - 2, p)) % p
    assert beta != 1 and pow(beta, 3, p) == 1 and (beta * beta + beta + 1) % p == 0
    return beta


# ---------------------------------------------------------------------------
# Minimal b and witnesses
# ---------------------------------------------------------------------------

def find_minimal_b(p: int, r: int, beta: int) -> Tuple[int, Tuple[int, int]]:
    for b in range(1, 1000):
        P = find_point(b, p)
        if P is None:
            continue
        if ec_mul(r, P, b, p) is None:
            return b, P
    raise RuntimeError("No valid b found")


def find_witness(p: int, r: int, b: int, P1: Tuple[int, int]) -> Tuple[int, int]:
    x1, y1 = P1
    for x in range(1, 500):
        if x == x1:
            continue
        y = sqrt_mod((x * x * x + b) % p, p)
        if y is not None and y != 0:
            P2 = (x, y)
            if on_curve(P2, b, p) and ec_mul(r, P2, b, p) is None:
                if P2 != P1 and P2 != ec_neg(P1, p):
                    return P2
    raise RuntimeError("No second witness found")


# ---------------------------------------------------------------------------
# 3-orbit and extension cofactors
# ---------------------------------------------------------------------------

def check_3_orbit(p: int, b: int, P: Tuple[int, int], beta: int) -> Dict:
    x, y = P
    phi_P = (beta * x % p, y)
    phi2_P = (beta * beta % p * x % p, y)
    
    ok = on_curve(phi_P, b, p) and on_curve(phi2_P, b, p)
    
    s1 = ec_add(P, phi_P, b, p)
    s2 = ec_add(s1, phi2_P, b, p) if s1 is not None else None
    sum_zero = s2 is None
    
    orbit_sizes = []
    for pt in (P, phi_P, phi2_P):
        orb = set()
        for lam in (1, beta, beta * beta % p):
            xp = lam * pt[0] % p
            orb.add((xp, pt[1] % p))
            orb.add((xp, (-pt[1]) % p))
        orbit_sizes.append(len(orb))
    
    return {
        "phi_on_curve": ok,
        "three_orbit_sum_zero": sum_zero,
        "orbit_sizes": orbit_sizes,
        "all_size_6": all(s == 6 for s in orbit_sizes)
    }


def extension_cofactors(p: int, r: int, L: int, M: int) -> Dict[int, int]:
    traces = six_traces(L, M)
    for t in traces:
        if p + 1 - t != r:
            continue
        t0, t1 = 2, t
        cof = {}
        for n in range(2, 6):
            tn = t * t1 - p * t0
            Nn = pow(p, n) + 1 - tn
            if Nn % r == 0:
                cof[n] = Nn // r
            else:
                cof[n] = None
            t0, t1 = t1, tn
        return cof
    return {n: None for n in range(2, 6)}


def verify_4p_t2_3v2(p: int, L: int, M: int) -> Dict:
    for t in six_traces(L, M):
        rem = 4 * p - t * t
        if rem % 3 == 0:
            v2 = rem // 3
            v = math.isqrt(v2)
            if v * v == v2:
                return {"ok": True, "trace": t, "v": v}
    return {"ok": False}


# ---------------------------------------------------------------------------
# Main per-k census
# ---------------------------------------------------------------------------

def run_k(k: int) -> Dict:
    print(f"\n=== k = {k} ===")
    sys.stdout.flush()
    
    # Literal minimum c ≡ 3 (mod 6)
    c = 3
    literal = None
    iter_count = 0
    while True:
        p = (1 << k) - c
        if p <= 0:
            break
        if p % 6 == 1 and is_prime(p):
            cm = cornacchia_4p(p)
            if cm:
                L, M = cm
                literal = {"c": c, "p": p, "L": L, "M": M}
                break
        c += 6
        iter_count += 1
        if iter_count % 1000 == 0:
            print(f"  literal search: c={c}, iter={iter_count}", flush=True)
        if c > 50000:
            break
    
    if not literal:
        return {"k": k, "ok": False, "error": "no literal minimum"}
    
    L, M = literal["L"], literal["M"]
    p_lit = literal["p"]
    twists_lit = get_twist_data(p_lit, L, M)
    print(f"  literal: c={literal['c']}, p={p_lit}")
    for td in twists_lit:
        print(f"    t={td['trace']:>10}  order={td['order']:>12}  prime={td['is_prime']}  pairs={td['pairs']}")
    
    # Scan for first prime twist
    c = literal["c"]
    chosen = None
    iter_count = 0
    while True:
        p = (1 << k) - c
        if p <= 0:
            break
        if p % 6 == 1 and is_prime(p):
            cm = cornacchia_4p(p)
            if cm:
                L, M = cm
                for td in get_twist_data(p, L, M):
                    if td["is_prime"]:
                        chosen = {"c": c, "p": p, "L": L, "M": M, **td}
                        break
                if chosen:
                    break
        c += 6
        iter_count += 1
        if iter_count % 1000 == 0:
            print(f"  chosen search: c={c}, iter={iter_count}", flush=True)
        if c > literal["c"] + 50000:
            break
    
    if not chosen:
        return {"k": k, "ok": False, "error": "no prime twist found"}
    
    print(f"  chosen: c={chosen['c']}, p={chosen['p']}, t={chosen['trace']}, r={chosen['order']}")
    
    p, r, t = chosen["p"], chosen["order"], chosen["trace"]
    L, M = chosen["L"], chosen["M"]
    
    # Verify certifications
    print(f"  Verifying certifications...", flush=True)
    assert 4 * p == L * L + 27 * M * M, f"CM failed: {4*p} != {L}^2 + 27*{M}^2"
    assert r == p + 1 - t, f"r mismatch: {r} != {p+1-t}"
    assert is_prime(p) and is_prime(r) and p % 6 == 1
    print(f"  Certifications OK", flush=True)
    
    # Beta and curve
    print(f"  Finding beta...", flush=True)
    beta = find_beta(p)
    print(f"  Beta={beta}, finding minimal b...", flush=True)
    b, P1 = find_minimal_b(p, r, beta)
    print(f"  b={b}, P1={P1}, finding witness...", flush=True)
    P2 = find_witness(p, r, b, P1)
    print(f"  b={b}, P1={P1}, P2={P2}", flush=True)
    
    # Hasse: 2r > p + 1 + 2(isqrt(p) + 1)
    h = math.isqrt(p)
    hasse_ok = 2 * r > p + 1 + 2 * (h + 1)
    print(f"    Hasse: 2r={2*r} > p+1+2(isqrt(p)+1)={p+1+2*(h+1)}  ok={hasse_ok}")
    assert hasse_ok
    
    # 4p = t^2 + 3v^2
    fourp = verify_4p_t2_3v2(p, L, M)
    print(f"    4p=t^2+3v^2: {fourp}")
    assert fourp["ok"]
    
    # 3-orbit
    orbit = check_3_orbit(p, b, P1, beta)
    print(f"    3-orbit: {orbit}")
    assert orbit["phi_on_curve"] and orbit["three_orbit_sum_zero"] and orbit["all_size_6"]
    
    # Extension cofactors
    cof = extension_cofactors(p, r, L, M)
    print(f"    C_n: {cof}")
    for n in range(2, 6):
        assert cof[n] is not None and isinstance(cof[n], int), f"C_{n} not integer: {cof[n]}"
    
    # Full twist data for chosen
    chosen_twists = get_twist_data(p, L, M)
    for td in chosen_twists:
        print(f"    t={td['trace']:>10}  order={td['order']:>12}  prime={td['is_prime']}  pairs={td['pairs']}")
    
    return {
        "k": k, "ok": True,
        "literal": {**literal, "twists": twists_lit},
        "chosen": {
            **chosen, "b": b, "P1": P1, "P2": P2, "beta": beta,
            "twists": chosen_twists,
            "hasse": hasse_ok,
            "fourp": fourp,
            "orbit": orbit,
            "cofactors": cof
        }
    }


def main():
    results = {}
    all_ok = True
    print("T-10631: Certified j=0 pseudo-Mersenne prime-order census for k=64,68,72")
    
    for k in (64, 68, 72):
        try:
            res = run_k(k)
            results[k] = res
            if not res.get("ok"):
                all_ok = False
        except Exception as e:
            all_ok = False
            results[k] = {"k": k, "ok": False, "error": str(e)}
            import traceback
            traceback.print_exc()
    
    print("\n" + "=" * 60)
    print("SUMMARY:")
    for k in (64, 68, 72):
        r = results.get(k, {})
        if r.get("ok"):
            ch = r["chosen"]
            print(f"  k={k}: c={ch['c']}, p=2^{k}-{ch['c']}, r={ch['order']}, b={ch['b']}, P1={ch['P1']}, P2={ch['P2']}")
        else:
            print(f"  k={k}: FAILED - {r.get('error', 'unknown')}")
    
    final = {"ok": all_ok, "results": {str(k): v for k, v in results.items()}}
    print("\n" + json.dumps(final, sort_keys=True))
    sys.exit(0 if all_ok else 1)


if __name__ == "__main__":
    main()