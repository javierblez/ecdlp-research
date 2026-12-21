def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

loesch = {a*a + 3*b*b for a in range(20) for b in range(20)}
p1, p2 = 0, 0
for p in range(5, 300):
    if not is_prime(p): continue
    if p % 3 == 1:
        assert p in loesch
        p1 += 1
    elif p % 3 == 2:
        assert p not in loesch
        p2 += 1

print(f"PASS: Mod-3 Loeschian obstruction verified on all primes < 300 ({p1}/{p1} p=1 mod 3 represented, 0/{p2} p=2 mod 3 represented).")
