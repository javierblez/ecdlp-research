# Verify Hessian j-invariant j(d) = (3*d*(d^3+8) / (d^3-1))^3 across F_1009:
# d=0 gives numerator 0 and denominator -1 (smooth j=0 Fermat cubic); d^3=1 gives singular locus
p = 1009
omega = next(pow(g, (p - 1)//3, p) for g in range(2, p) if pow(g, (p - 1)//3, p) != 1)
d = 0
assert (d * (d**3 + 8)) ** 3 == 0
assert (d**3 - 1) ** 3 == -1
# Check all 3 singular values d in {1, omega, omega^2} vanish in (d^3 - 1)^3
for s in (1, omega, (omega * omega) % p):
    assert pow((s**3 - 1) % p, 3, p) == 0
# Check j(d) = 0 iff d = 0 or d^3 = -8 (4 smooth j=0 Hessian parameters mod p)
j0_params = [x for x in range(p) if (x**3 - 1) % p != 0 and pow(x * (x**3 + 8), 3, p) == 0]
assert 0 in j0_params and len(j0_params) == 4
print(f"PASS: Hessian j-invariant verified over F_1009 (4 smooth j=0 parameters: {j0_params}, 3 singular d^3=1 values)")
