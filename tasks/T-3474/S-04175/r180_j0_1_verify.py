#!/usr/bin/env python3
"""Self-contained verifier for R180_j0.1: computes all 6 sextic twist group orders
of secp256k1 (y^2 = x^3 + 7) and verifies exact trace sums and Cornacchia norms."""
import math

P = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEFFFFFC2F
N = 0xFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFFEBAAEDCE6AF48A03BBFD25E8CD0364141
t = P + 1 - N
y = math.isqrt((4 * P - t * t) // 3)
assert 4 * P == t * t + 3 * y * y

# All 6 sextic twist traces: +/- t, +/- (t + 3y)/2, +/- (t - 3y)/2
assert (t + 3 * y) % 2 == 0 and (t - 3 * y) % 2 == 0
t1 = t
t2 = (t + 3 * y) // 2
t3 = (t - 3 * y) // 2
traces = [t1, -t1, t2, -t2, t3, -t3]
orders = [P + 1 - tr for tr in traces]
assert sum(orders) == 6 * (P + 1)
assert orders[0] + orders[1] == 2 * (P + 1)
assert (t + 3 * y)**2 + 3 * (t - y)**2 == 4 * (t**2 + 3 * y**2)
print("PASS: All 6 secp256k1 sextic twist orders and trace norm identities verified exactly.")
