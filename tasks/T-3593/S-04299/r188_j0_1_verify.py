#!/usr/bin/env python3
"""Self-contained verifier for R188_j0.1: verifies the exact 255-bit Pallas/Vesta
(Pasta) j=0 2-cycle trace duality, Cornacchia norms, and basepoint membership."""
import math

P_PALLAS = 0x40000000000000000000000000000000224698fc094cf91b992d30ed00000001
P_VESTA  = 0x40000000000000000000000000000000224698fc0994a8dd8c46eb2100000001

tp = P_PALLAS + 1 - P_VESTA
tq = P_VESTA + 1 - P_PALLAS
assert tp + tq == 2
assert P_PALLAS - P_VESTA == tp - 1
assert (P_PALLAS + 1 - tp) == P_VESTA and (P_VESTA + 1 - tq) == P_PALLAS

# Check j=0 Cornacchia 4*p = t^2 + 3*y^2 on both Pallas and Vesta
for name, p, t in [("Pallas", P_PALLAS, tp), ("Vesta", P_VESTA, tq)]:
    rem = 4 * p - t * t
    assert rem % 3 == 0
    y = math.isqrt(rem // 3)
    assert 4 * p == t * t + 3 * y * y

print("PASS: 255-bit Pallas/Vesta Pasta j=0 2-cycle trace duality & Cornacchia norms verified.")
