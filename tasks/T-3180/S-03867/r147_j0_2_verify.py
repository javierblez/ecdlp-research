p, b = 2003, 7
def add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0: return None
        lam = (3 * x1 * x1 * pow(2 * y1, -1, p)) % p
    else:
        lam = ((y2 - y1) * pow(x2 - x1, -1, p)) % p
    x3 = (lam * lam - x1 - x2) % p
    return (x3, (lam * (x1 - x3) - y1) % p)

def mul3(P):
    return add(add(P, P), P)

checked = 0
inv9, inv27 = pow(9, -1, p), pow(27, -1, p)
for x in range(1, p):
    rhs = (x**3 + b) % p
    y = pow(rhs, (p + 1) // 4, p)
    if (y * y) % p == rhs:
        X1 = ((x**3 + 4 * b) * pow(x * x, -1, p)) % p
        Y1 = (y * (x**3 - 8 * b) * pow(x**3, -1, p)) % p
        if X1 == 0: continue
        b1 = (-27 * b) % p
        X2 = ((X1**3 + 4 * b1) * pow(X1 * X1, -1, p)) % p
        Y2 = (Y1 * (X1**3 - 8 * b1) * pow(X1**3, -1, p)) % p
        assert (Y2 * Y2 - (X2**3 + 729 * b)) % p == 0
        P_back = ((X2 * inv9) % p, (Y2 * inv27) % p)
        P3 = mul3((x, y))
        assert P3 is not None and P_back == P3
        checked += 1
        if checked >= 200: break

assert checked == 200
print(f"PASS: Composed dual 3-isogeny phi_hat(phi(P)) / (9, 27) == [3]P verified on {checked}/200 points mod {p}.")
