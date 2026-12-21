# Exact point count across all 6 j=0 twist classes y^2 = x^3 + g^k over F_1009 (p = 1 mod 6)
p = 1009
g = 11  # primitive root mod 1009
assert pow(g, (p - 1) // 2, p) == p - 1 and pow(g, (p - 1) // 3, p) != 1

def count_j0(b):
    cnt = 1  # point at infinity
    for x in range(p):
        rhs = (x**3 + b) % p
        if rhs == 0: cnt += 1
        elif pow(rhs, (p - 1) // 2, p) == 1: cnt += 2
    return cnt

traces = [p + 1 - count_j0(pow(g, k, p)) for k in range(6)]
assert sum(traces) == 0
assert sum(t * t for t in traces) == 12 * p  # since sum_{3 pairs} (2t)^2 = 6*(4p) = 24p -> sum_{6} t^2 = 12p!
# Also verify 4*p = t^2 + 3*v^2 for the quadratic twist pair (t0, -t0)
t0 = traces[0]
assert (4 * p - t0 * t0) % 3 == 0
v2 = (4 * p - t0 * t0) // 3
v = int(v2**0.5)
assert v * v == v2
expected = sorted([t0, -t0, (t0 + 3*v)//2, (t0 - 3*v)//2, (-t0 + 3*v)//2, (-t0 - 3*v)//2])
assert sorted(traces) == expected

print(f"PASS: Exact 6-twist j=0 trace spectrum {sorted(traces)} verified on F_{p} (sum=0, sum_sq={12*p}).")
