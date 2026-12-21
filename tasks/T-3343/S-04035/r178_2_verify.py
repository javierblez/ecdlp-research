import math

# Verify exponential GHS genus growth 2^n >= n + 1 and Gaudry index-calculus vs Pollard-rho crossover
for n in range(0, 65):
    assert (1 << n) >= n + 1

# For characteristic-2 GHS cover of generic curve over F_{2^n}, genus g ~ 2^(m-1) for magic number m ~ n
# Gaudry complexity O(g! * q^2) explodes past Pollard-rho O(2^(n/2)) once g >= n/2
rho_beats_ghs = 0
for n in range(4, 33):
    g_generic = 1 << (n - 1)
    assert g_generic >= n
    log2_rho = n / 2.0
    # Lower bound on log2(g! * 2^2) via Stirling / sum of logs
    log2_gaudry = 2.0 + math.lgamma(min(g_generic, 1000) + 1) / math.log(2)
    if log2_gaudry > log2_rho:
        rho_beats_ghs += 1

assert rho_beats_ghs == 29
print("PASS: Exponential GHS genus bound 2^n >= n+1 (n=0..64) and Pollard-rho dominance over generic GHS (29/29 degrees n=4..32) verified.")
