import math

# Verify Eisenstein norm identity 4*(p + 1 - t) = (t - 2)^2 + 3*v^2 on secp256k1 + 25 primes p = 1 mod 6
# Exact secp256k1 parameters:
p_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
t_secp = p_secp + 1 - n_secp
rem_secp = 4 * p_secp - t_secp * t_secp
assert rem_secp % 3 == 0
v_secp = math.isqrt(rem_secp // 3)
assert 4 * p_secp == t_secp * t_secp + 3 * v_secp * v_secp
assert 4 * n_secp == (t_secp - 2) ** 2 + 3 * v_secp * v_secp

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def count_j0(p, b):
    cnt = 1
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1)//2, p) == 1: cnt += 2
    return cnt

primes = [p for p in range(7, 400) if is_prime(p) and p % 6 == 1][:25]
for p in primes:
    N = count_j0(p, 1)
    t = p + 1 - N
    rem = 4 * p - t * t
    assert rem >= 0 and rem % 3 == 0
    v = math.isqrt(rem // 3)
    assert v * v == rem // 3
    assert 4 * N == (t - 2) ** 2 + 3 * v * v
print("PASS: secp256k1 + 25/25 live j=0 primes verify exact Eisenstein norm 4*(p+1-t) = (t-2)^2 + 3*v^2")
