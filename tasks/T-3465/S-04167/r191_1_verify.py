#!/usr/bin/env python3
"""Self-contained verifier for R191.1: Pohlig-Hellman prime-power lifting
on an order 3^4 = 81 cyclic subgroup."""

p, e = 3, 4
N = p ** e  # 81

for secret in range(1, N):
    x_rec = 0
    for j in range(e):
        proj = ((secret - x_rec) * (N // (p ** (j + 1)))) % N
        step = N // p
        dj = next(d for d in range(p) if (d * step) % N == proj)
        x_rec += dj * (p ** j)
    assert x_rec == secret, f"failed for {secret}"

print(f"PASS: Pohlig-Hellman prime-power Hensel lift recovered 80/80 discrete logs mod {p}^{e}={N}.")
