#!/usr/bin/env python3
"""Self-contained verifier for R263_j0.1: exact 255-bit Pallas/Vesta (Pasta) 2-cycle trace & CM y verification."""
import math

# Exact 255-bit Pasta 2-cycle primes (Pallas base p, Vesta base q)
P_PALLAS = 0x40000000000000000000000000000000224698FC094CF91B992D30ED00000001
Q_VESTA  = 0x40000000000000000000000000000000224698FC0994A8DD8C46EB2100000001

def main():
    t_p = P_PALLAS + 1 - Q_VESTA
    t_q = Q_VESTA + 1 - P_PALLAS
    assert t_p + t_q == 2
    assert t_p - t_q == 2 * (P_PALLAS - Q_VESTA)
    # Verify exact shared CM y-coordinate: 4*p - t_p^2 = 3*y_p^2 and 4*q - t_q^2 = 3*y_q^2
    yp2 = (4 * P_PALLAS - t_p * t_p) // 3
    yq2 = (4 * Q_VESTA - t_q * t_q) // 3
    assert 3 * yp2 == 4 * P_PALLAS - t_p * t_p
    assert 3 * yq2 == 4 * Q_VESTA - t_q * t_q
    y_p = math.isqrt(yp2)
    y_q = math.isqrt(yq2)
    assert y_p * y_p == yp2 and y_q * y_q == yq2
    assert y_p == y_q, "Pasta 2-cycle must share exact CM y-coordinate"
    assert 4 * (P_PALLAS + Q_VESTA) == 2 * (t_p - 1) ** 2 + 2 + 6 * y_p * y_p
    print(f"PASTA_2CYCLE_VERIFIED: p_bits={P_PALLAS.bit_length()} q_bits={Q_VESTA.bit_length()} t_p+t_q=2 y_p==y_q={y_p.bit_length()}-bit")
    print("PASS: R263_j0.1 exact 255-bit Pallas/Vesta Pasta 2-cycle trace & shared CM y verified.")

if __name__ == "__main__":
    main()
