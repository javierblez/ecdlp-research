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
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

primes = [p for p in range(37, 250) if is_prime(p)][:10]
for p in primes:
    t1 = p + 1 - count_j0(p, 7)
    # Recurrence t_0 = 2, t_1 = t, t_{n+2} = t*t_{n+1} - p*t_n
    tr = [2, t1]
    for _ in range(10):
        tr.append(t1 * tr[-1] - p * tr[-2])
    # Verify against complex Frobenius roots pi1, pi2
    disc = t1 * t1 - 4 * p
    assert disc <= 0
    im = (-disc) ** 0.5 / 2.0
    pi1 = complex(t1 / 2.0, im)
    pi2 = complex(t1 / 2.0, -im)
    for n in range(1, 10):
        val = (pi1**n + pi2**n).real
        assert abs(val - tr[n]) < 1e-4 * max(1, abs(tr[n]))

print(f"PASS: Frobenius trace recurrence t_(n+2) = t*t_(n+1) - p*t_n verified for n=1..9 across {len(primes)} curves.")
