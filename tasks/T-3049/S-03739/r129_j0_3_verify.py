import random

def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

def is_square(x, p):
    return pow(x % p, (p - 1) // 2, p) == 1

def ed_add(P, Q, a, d, p):
    x1, y1 = P; x2, y2 = Q
    dxxyy = (d * x1 * x2 * y1 * y2) % p
    den1 = (1 + dxxyy) % p
    den2 = (1 - dxxyy) % p
    assert den1 != 0 and den2 != 0, "Complete Edwards denominator vanished!"
    x3 = ((x1 * y2 + y1 * x2) * pow(den1, p - 2, p)) % p
    y3 = ((y1 * y2 - a * x1 * x2) * pow(den2, p - 2, p)) % p
    return (x3, y3)

def on_ed(P, a, d, p):
    x, y = P
    return (a * x * x + y * y - 1 - d * x * x * y * y) % p == 0

curves = []
for p in range(211, 2000):
    if is_prime(p) and p % 4 == 1:
        a = 1
        for d in range(2, 50):
            if not is_square(d, p):
                curves.append((p, a, d))
                break
    if len(curves) == 10:
        break

rng = random.Random(20261221)
total_checks = 0
for p, a, d in curves:
    pts = []
    for x in range(p):
        num = (1 - a * x * x) % p
        den = (1 - d * x * x) % p
        if den == 0: continue
        y2 = (num * pow(den, p - 2, p)) % p
        if y2 == 0:
            pts.append((x, 0))
        elif is_square(y2, p):
            # Tonelli-Shanks or brute since p < 2000
            for y in range(1, (p + 1) // 2):
                if (y * y) % p == y2:
                    pts.append((x, y))
                    pts.append((x, p - y))
                    break
        if len(pts) >= 40:
            break
    assert len(pts) >= 20
    for _ in range(25):
        P, Q, R = rng.choice(pts), rng.choice(pts), rng.choice(pts)
        PQ = ed_add(P, Q, a, d, p)
        QP = ed_add(Q, P, a, d, p)
        assert PQ == QP and on_ed(PQ, a, d, p)
        assert ed_add(PQ, R, a, d, p) == ed_add(P, ed_add(Q, R, a, d, p), a, d, p)
        # Unified doubling
        P2 = ed_add(P, P, a, d, p)
        assert on_ed(P2, a, d, p)
        total_checks += 1

print(f"PASS: Complete Twisted Edwards commutativity, associativity, and unified doubling verified on {total_checks} triples across {len(curves)} curves.")
