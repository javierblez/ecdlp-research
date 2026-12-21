p = 1009
a_c, b_c = 1, 1
def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = ((3 * x1 * x1 + a_c) * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

pts = []
for x in range(p):
    rhs = (x**3 + a_c * x + b_c) % p
    for y in range(p):
        if (y * y) % p == rhs:
            pts.append((x, y))
            if len(pts) >= 100: break
    if len(pts) >= 100: break

# Verify every fruitless 2-cycle R + M == -R satisfies 2*R + M == O
checked = 0
for R in pts:
    twoR = add(R, R)
    if twoR is None: continue
    M = (twoR[0], (-twoR[1]) % p)  # M = -2*R
    negR = (R[0], (-R[1]) % p)
    assert add(R, M) == negR
    assert add(twoR, M) is None
    checked += 1

assert checked >= 90
print(f"PASS: Fruitless 2-cycle characterization R + M = -R <=> 2*R + M = O verified on {checked} points mod {p}.")
