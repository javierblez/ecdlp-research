# Verify M-type sextic-twist curve preservation (w^3*Y)^2 = (w^2*X)^3 + b*w^6 on 25 live BN254 G1 points
p = 21888242871839275222246405745257275088696311157297823662689037894645226208583
b = 3

def ec_add(P, Q):
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        m = (3 * x1 * x1 * pow(2 * y1, p - 2, p)) % p
    else:
        m = ((y2 - y1) * pow((x2 - x1) % p, p - 2, p)) % p
    x3 = (m * m - x1 - x2) % p
    y3 = (m * (x1 - x3) - y1) % p
    return (x3, y3)

w = 17
w2, w3, w6 = pow(w, 2, p), pow(w, 3, p), pow(w, 6, p)
P = (1, 2)
for _ in range(25):
    X, Y = P
    assert (Y*Y - (pow(X, 3, p) + b)) % p == 0
    x, y = (w2 * X) % p, (w3 * Y) % p
    assert (y*y - (pow(x, 3, p) + b * w6)) % p == 0
    P = ec_add(P, (1, 2))
print("PASS: 25/25 live BN254 points verify M-type sextic-twist scaling (w^2*X, w^3*Y)")
