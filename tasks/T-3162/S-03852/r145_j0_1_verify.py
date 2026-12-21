import random

# Quadratic extension F_p[w]/(w^2 - v) modeling F_{p^{12}} / F_{p^6} unitary elements a^2 - v*b^2 = 1
p = 2003
v = 2  # non-square mod 2003 (2003 = 3 mod 8 -> 2 is non-square)
assert pow(v, (p - 1) // 2, p) == p - 1

def q_mul(x, y): return ((x[0]*y[0] + v*x[1]*y[1]) % p, (x[0]*y[1] + x[1]*y[0]) % p)
def q_pow(x, e):
    R = (1, 0); S = x
    while e > 0:
        if e & 1: R = q_mul(R, S)
        S = q_mul(S, S); e >>= 1
    return R

# Generate 200 unitary elements via f^(p - 1) (exact easy-part projection!)
rng = random.Random(14501)
for _ in range(200):
    f = (rng.randint(1, p - 1), rng.randint(1, p - 1))
    u = q_pow(f, p - 1)
    a, b = u
    assert (a*a - v*b*b) % p == 1
    # Free conjugate inverse (a, -b)!
    assert q_mul((a, b), (a, (-b) % p)) == (1, 0)

print("PASS: Cyclotomic unitary subgroup G_{Phi_6} free conjugate inverse (a + bw)*(a - bw) = 1 verified on 200 projected elements.")
