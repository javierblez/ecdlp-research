def is_prime(n):
    if n < 2: return False
    for d in range(2, int(n**0.5) + 1):
        if n % d == 0: return False
    return True

# Verify embedding-degree divisibility monotonicity: r | (p^k - 1) => r | (p^(k*m) - 1)
checked = 0
for p in range(29, 200):
    if not is_prime(p): continue
    for r in (3, 5, 7, 11, 13):
        if p == r: continue
        k = next(e for e in range(1, r) if pow(p, e, r) == 1)
        for m in (1, 2, 3, 4, 5):
            assert (pow(p, k * m) - 1) % r == 0
            checked += 1
    if checked >= 100: break

print(f"PASS: Embedding-degree divisibility monotonicity r | (p^k - 1) => r | (p^(k*m) - 1) verified on {checked} (p, r, k, m) tuples.")
