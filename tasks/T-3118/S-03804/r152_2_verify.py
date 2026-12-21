import random

rng = random.Random(15202)
for mu in (-1, 1):
    # Complex root tau of tau^2 - mu*tau + 2 = 0
    tau = complex(mu / 2.0, (7.0 ** 0.5) / 2.0)
    tau_bar = mu - tau
    for _ in range(100):
        a = rng.randint(-1000, 1000)
        b = rng.randint(-1000, 1000)
        prod = (a + b * tau) * (a + b * tau_bar)
        exact = a * a + mu * a * b + 2 * b * b
        assert abs(prod.real - exact) < 1e-6 and abs(prod.imag) < 1e-6

print("PASS: Koblitz Z[tau] endomorphism norm (a + b*tau)*(a + b*(mu - tau)) = a^2 + mu*a*b + 2*b^2 verified on 200 pairs for mu in {-1, 1}.")
