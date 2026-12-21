def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(11, 200) if is_prime(p) and p % 3 == 2][:10]
for p in primes:
    # F_{p^2} = F_p[w]/(w^2 + w + 1)
    def mul(a, b):
        # (a0 + a1*w)*(b0 + b1*w) = (a0*b0 - a1*b1) + (a0*b1 + a1*b0 - a1*b1)*w
        return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0] - a[1]*b[1]) % p)
    w = (0, 1)
    w2 = mul(w, w)
    assert ((w2[0] + w[0] + 1) % p, (w2[1] + w[1]) % p) == (0, 0)
    assert mul(w2, w) == (1, 0)
    for x in range(1, min(p, 20)):
        wx = mul(w, (x, 0))
        wx3 = mul(mul(wx, wx), wx)
        assert ((wx3[0] + 7) % p, wx3[1]) == ((x**3 + 7) % p, 0)

print(f"PASS: Supersingular F_{{p^2}} distortion map psi(x,y)=(w*x,y) verified across {len(primes)} primes p = 2 mod 3.")
