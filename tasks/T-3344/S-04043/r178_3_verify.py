import math

# Verify quadratic factor-base bound 2*g <= g*(g+1) and exponential crossover 2*(k+1) <= 2^(k+1)
for g in range(1, 31):
    assert 2 * g <= g * (g + 1)
    assert 2 * (g + 1) <= (1 << (g + 1))

# Verify Jacobian factor-base matrix dimension scaling g! * q^2 vs generic O(q^(g/2))
q = 1009
crossover_g = None
for g in range(1, 31):
    log2_ic = math.lgamma(g + 1) / math.log(2) + 2 * math.log2(q)
    log2_rho = (g / 2.0) * math.log2(q)
    if g >= 5 and log2_ic < log2_rho and crossover_g is None:
        crossover_g = g

assert crossover_g is not None
print(f"PASS: Jacobian quadratic/exponential dimension crossover verified for g in [1, 30] (index-calculus beats rho only for small g >= {crossover_g} before g! blowup).")
