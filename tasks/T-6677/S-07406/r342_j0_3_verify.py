# Verify exact #E(F_{p^2}) = #E(F_p) * #E^t(F_p) by direct point counting over F_p and F_{p^2} on 10 primes
def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_fp(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1)//2, p) == 1: cnt += 2
    return cnt

def count_fp2(p, b):
    n = next(z for z in range(2, p) if pow(z, (p - 1)//2, p) == p - 1)
    def sq(a): return ((a[0]*a[0] + n*a[1]*a[1]) % p, (2*a[0]*a[1]) % p)
    def cube(a):
        s = sq(a)
        return ((a[0]*s[0] + n*a[1]*s[1]) % p, (a[0]*s[1] + a[1]*s[0]) % p)
    squares = {}
    for y0 in range(p):
        for y1 in range(p):
            s = sq((y0, y1))
            squares[s] = squares.get(s, 0) + 1
    cnt = 1
    for x0 in range(p):
        for x1 in range(p):
            c = cube((x0, x1))
            rhs = ((c[0] + b) % p, c[1])
            cnt += squares.get(rhs, 0)
    return cnt

primes = [p for p in range(5, 45) if is_prime(p)][:10]
for p in primes:
    n = next(z for z in range(2, p) if pow(z, (p - 1)//2, p) == p - 1)
    b = 1
    N1 = count_fp(p, b)
    # Quadratic twist of y^2 = x^3 + b is y^2 = x^3 + b*n^3
    Nt = count_fp(p, (b * n**3) % p)
    N2 = count_fp2(p, b)
    t = p + 1 - N1
    assert N1 + Nt == 2 * (p + 1)
    assert N2 == N1 * Nt == p*p + 1 - (t*t - 2*p)
print("PASS: 10/10 primes verify exact #E(F_{p^2}) = #E(F_p) * #E^t(F_p) by direct point counting")
