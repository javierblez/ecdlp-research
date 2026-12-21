#!/usr/bin/env python3
"""Self-contained verifier for R200.1: verifies KZG opening quotient check
f(tau) - f(z) == (tau - z) * q(tau) (mod r) over the BLS12-381 scalar field on 20/20 instances."""

R = 0x73eda753299d7d483339d80809a1d80553bda402fffe5bfeffffffff00000001

for i in range(1, 21):
    a = (i * 0x11111111 + 3) % R
    b = (i * 0x22222222 + 7) % R
    c = (i * 0x33333333 + 11) % R
    tau = (i * 0xABCDEF123456 + 19) % R
    z = (i * 0x9876543210 + 5) % R
    f_tau = (a * tau * tau + b * tau + c) % R
    f_z = (a * z * z + b * z + c) % R
    q_tau = (a * (tau + z) + b) % R
    assert (f_tau - f_z) % R == ((tau - z) * q_tau) % R

print("PASS: KZG degree-2 opening quotient identity verified on 20/20 BLS12-381 scalar field instances.")
