import random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

n_secp = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
lam_secp = 0x5363AD4CC05C30E0A5261C028812645A122E22EA20816678DF02967C1B23BD72

moduli = [(n_secp, lam_secp)]
for p in range(61, 500):
    if is_prime(p) and p % 3 == 1:
        w = next(pow(g, (p - 1) // 3, p) for g in range(2, p) if pow(g, (p - 1) // 3, p) != 1)
        moduli.append((p, w))
    if len(moduli) == 11:
        break

rng = random.Random(13203)
checked = 0
for mod, w in moduli:
    w2 = (w * w) % mod
    for _ in range(20):
        a = rng.randint(-10**6, 10**6)
        b = rng.randint(-10**6, 10**6)
        alpha = (a + b * w) % mod
        alpha_bar = (a + b * w2) % mod
        tr = (2 * a - b) % mod
        nm = (a * a - a * b + b * b) % mod
        assert (alpha + alpha_bar) % mod == tr
        assert (alpha * alpha - tr * alpha + nm) % mod == 0
        checked += 1

print(f"PASS: Eisenstein conjugate trace 2a - b and minimal polynomial verified on {checked} pairs across secp256k1 + 10 j=0 primes.")
