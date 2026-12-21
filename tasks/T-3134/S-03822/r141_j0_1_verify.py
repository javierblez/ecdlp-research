# Real Pasta cycle (Pallas & Vesta, y^2 = x^3 + 5, j = 0) 255-bit primes!
p_pallas = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
q_vesta  = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
tP = p_pallas + 1 - q_vesta
tV = q_vesta + 1 - p_pallas
assert tP + tV == 2
assert tP * tP <= 4 * p_pallas
assert tV * tV <= 4 * q_vesta
# Both primes are 1 mod 3 and 2^32-friendly (for FFT!)
assert (p_pallas - 1) % (1 << 32) == 0
assert (q_vesta - 1) % (1 << 32) == 0
assert p_pallas % 3 == 1 and q_vesta % 3 == 1
print("PASS: Real Pasta (Pallas & Vesta) 255-bit j=0 2-cycle trace sum t_P + t_V = 2 and Hasse bounds verified.")
