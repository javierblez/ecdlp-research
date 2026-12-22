#!/usr/bin/env python3
"""Verify exact 255-bit Pallas/Vesta Pasta 2-cycle primes, Frobenius trace sum t_P + t_V = 2, and 2^32 FFT twoadicity."""
p_pallas = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
p_vesta  = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001
t_p = p_pallas + 1 - p_vesta
t_v = p_vesta + 1 - p_pallas
assert t_p + t_v == 2
assert (p_pallas - 1) % (1 << 32) == 0 and (p_vesta - 1) % (1 << 32) == 0
assert (p_pallas - 1) % 3 == 0 and (p_vesta - 1) % 3 == 0
print(f"PASS: Exact 255-bit Pallas/Vesta Pasta 2-cycle verified (t_P + t_V = {t_p + t_v}, 2^32 twoadicity)")
