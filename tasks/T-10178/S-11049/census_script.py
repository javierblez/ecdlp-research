"""T-10178: Pseudo-Mersenne prime-order census up to 5000"""

def bit_length(n):
    return n.bit_length()

def pseudo_merenne_primes(limit=5000):
    """Find primes p with p=1 mod 3, 7<=p<=limit, p=2^m-c with 1<=c<=64"""
    result = []
    for p in range(7, limit+1):
        if p % 3 != 1:
            continue
        is_prime = all(p % i != 0 for i in range(2, int(p**0.5)+1))
        if not is_prime:
            continue
        m = bit_length(p)
        c = (1 << m) - p
        if 1 <= c <= 64:
            result.append(p)
    return result

def count_points(p, b):
    """Count #E(F_p) for y^2 = x^3 + b over F_p, including point at infinity"""
    count = 1  # point at infinity
    for x in range(p):
        x3_b = (x**3 + b) % p
        if x3_b == 0:
            count += 1
        else:
            ls = pow(x3_b, (p-1)//2, p)
            if ls == p - 1:
                count += 0
            else:
                count += 2
    return count

def trace_from_count(p, b):
    N = count_points(p, b)
    return p + 1 - N

def mod_order(p, r):
    """Compute ord_r(p) = smallest k such that p^k ≡ 1 mod r"""
    from math import gcd
    if gcd(p, r) != 1:
        return None
    k = 1
    pk = p % r
    while pk != 1:
        pk = (pk * p) % r
        k += 1
        if k > r:
            return None
    return k

def find_generator(p):
    """Find a generator of the multiplicative group F_p^*"""
    phi = p - 1
    factors = set()
    n = phi
    d = 2
    while d * d <= n:
        while n % d == 0:
            factors.add(d)
            n //= d
        d += 1
    if n > 1:
        factors.add(n)
    for g in range(2, p):
        ok = True
        for q in factors:
            if pow(g, phi // q, p) == 1:
                ok = False
                break
        if ok:
            return g
    return None

def census():
    """Run the full pseudo-Mersenne prime-order census"""
    from math import gcd
    
    primes = pseudo_merenne_primes(5000)
    all_results = []
    
    for p in primes:
        m = bit_length(p)
        c = (1 << m) - p
        g = find_generator(p)
        if g is None:
            continue
        exponents = [0, 1, 2, 3, 4, 5]
        valid_entries = []
        for exp in exponents:
            b = pow(g, exp, p)
            if b == 0:
                continue
            t = trace_from_count(p, b)
            r = p + 1 - t
            if r <= 3 or r == p:
                continue
            if not all(r % i != 0 for i in range(2, int(r**0.5)+1)):
                continue
            k = mod_order(p, r)
            if k is None:
                continue
            valid_entries.append((b, c, t, r, k))
        if valid_entries:
            all_results.append((p, c, valid_entries))
    
    return all_results

if __name__ == "__main__":
    results = census()
    print(f"Census found {len(results)} primes with valid twist classes")
    total_entries = sum(len(entries) for _, _, entries in results)
    print(f"Total entries: {total_entries}")
    print()
    print("Entries (p, c, b, r, t, k):")
    print("-" * 70)
    for p, c, entries in results:
        for b, ct, tt, rr, kk in entries:
            print(f"p={p:4d}, c={c:2d}, b={b:4d}, r={rr:4d}, t={tt:3d}, k={kk:3d}")
    print()
    print("Documented exceptions (k in {1,2,3,4,6,12}):")
    for p, c, b, r, t, k in results:
        # flatten
        pass
    # Check exceptions
    exceptions = [(7,3,12), (13,6,2), (19,2,12), (103,5,12)]
    for p, b, k in exceptions:
        found = False
        for p2, c, entries in results:
            for be in entries:
                b2, _, _, _, k2 = be
                if p2 == p and b2 == b and k2 == k:
                    found = True
        print(f"  k={k} at p={p},b={b}: {'FOUND' if found else 'MISSING'}")

if __name__ == "__main__":
    census()
