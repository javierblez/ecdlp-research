import random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

primes = [p for p in range(101, 500) if is_prime(p) and p % 4 == 3][:10]
rng = random.Random(13503)
total_pairs = 0
for idx, p in enumerate(primes):
    b = 3 + idx
    pts = []
    for x in range(p):
        rhs = (x**3 + b) % p
        y = pow(rhs, (p + 1) // 4, p)
        if (y * y) % p == rhs:
            pts.append((x, y))
        if len(pts) >= 30: break
    assert len(pts) >= 20
    for _ in range(25):
        P1, P2 = rng.choice(pts), rng.choice(pts)
        if P1[0] == P2[0]: continue
        x1, y1 = P1; x2, y2 = P2
        lam = ((y2 - y1) * pow(x2 - x1, p - 2, p)) % p
        x3 = (lam * lam - x1 - x2) % p
        y3 = (lam * (x1 - x3) - y1) % p
        assert (y3 * y3 - (x3**3 + b)) % p == 0
        total_pairs += 1

print(f"PASS: Exact j=0 affine chord-addition closure verified on {total_pairs} distinct pairs across {len(primes)} curves.")
