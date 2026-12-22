# Verify exact sextic-twist trace second-moment sum sum(t_k^2) = 12*p on 25 live prime fields p = 1 mod 6
# by directly counting points on all 6 sextic twists y^2 = x^3 + g^k (k = 0..5) where g is a primitive root mod p
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def primitive_root(p):
    phi = p - 1
    facs = set()
    n = phi; d = 2
    while d * d <= n:
        while n % d == 0:
            facs.add(d); n //= d
        d += 1
    if n > 1: facs.add(n)
    for g in range(2, p):
        if all(pow(g, phi // q, p) != 1 for q in facs):
            return g
    raise RuntimeError("no prim root")

def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1)//2, p) == 1: cnt += 2
    return cnt

primes = [p for p in range(7, 400) if is_prime(p) and p % 6 == 1][:25]
assert len(primes) == 25
for p in primes:
    g = primitive_root(p)
    traces = [p + 1 - count_j0(p, pow(g, k, p)) for k in range(6)]
    assert sum(traces) == 0
    assert sum(t * t for t in traces) == 12 * p
    # Check 2*t_k sum of squares == 48*p
    assert sum((2 * t) ** 2 for t in traces) == 48 * p
print("PASS: 25/25 live j=0 sextic-twist families (150 curves) verify sum(t_k)=0 and sum((2*t_k)^2)=48*p")
