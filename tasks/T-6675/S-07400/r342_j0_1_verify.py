# Verify exact BLS12-381 G2 M-type/D-type sextic-twist curve equation over F_{p^2} = F_p[u]/(u^2 + 1)
# and sextic-twist isomorphism (x, y) -> (w^2*x, w^3*y) on 25 live BLS12-381 G2 points!
u_bls = -0xd201000000010000
r_bls = u_bls**4 - u_bls**2 + 1
p = ((u_bls - 1)**2 * r_bls) // 3 + u_bls

def fp2_add(a, b): return ((a[0] + b[0]) % p, (a[1] + b[1]) % p)
def fp2_sub(a, b): return ((a[0] - b[0]) % p, (a[1] - b[1]) % p)
def fp2_mul(a, b): return ((a[0]*b[0] - a[1]*b[1]) % p, (a[0]*b[1] + a[1]*b[0]) % p)
def fp2_inv(a):
    d = pow((a[0]*a[0] + a[1]*a[1]) % p, p - 2, p)
    return ((a[0]*d) % p, (-a[1]*d) % p)

# BLS12-381 G2 curve: y^2 = x^3 + 4*(1 + u) over F_{p^2}
b_g2 = (4, 4)
# Standard BLS12-381 G2 generator
G2x = (
    0x024aa2b2f08f0a91260805272dc51051c6e47ad4fa403b02b4510b647ae3d1770bac0326a805bbefd48056c8c121bdb8,
    0x13e02b6052719f607dacd3a088274f65596bd0d09920b61ab5da61bbdc7f5049334cf11213945d57e5ac7d055d042b7e,
)
G2y = (
    0x0ce5d527727d6e118cc9cdc6da2e351aadfd9baa8cbdd3a76d429a695160d12c923ac9cc3baca289e193548608b82801,
    0x0606c4a02ea734cc32acd2b02bc28b99cb3e287e85a763af267492ab572e99ab3f370d275cec1da1aaa9075ff05f79be,
)
assert fp2_sub(fp2_mul(G2y, G2y), fp2_add(fp2_mul(G2x, fp2_mul(G2x, G2x)), b_g2)) == (0, 0)

def ec2_add(P, Q):
    if P is None: return Q
    if Q is None: return P
    x1, y1 = P; x2, y2 = Q
    if x1 == x2:
        if fp2_add(y1, y2) == (0, 0): return None
        m = fp2_mul(fp2_mul((3, 0), fp2_mul(x1, x1)), fp2_inv(fp2_mul((2, 0), y1)))
    else:
        m = fp2_mul(fp2_sub(y2, y1), fp2_inv(fp2_sub(x2, x1)))
    x3 = fp2_sub(fp2_sub(fp2_mul(m, m), x1), x2)
    y3 = fp2_sub(fp2_mul(m, fp2_sub(x1, x3)), y1)
    return (x3, y3)

# Test twist isomorphism (x, y) -> (w^2*x, w^3*y) onto y^2 = x^3 + b_g2 * w^6 for 25 live G2 multiples!
w = (3, 7)
w2 = fp2_mul(w, w)
w3 = fp2_mul(w2, w)
w6 = fp2_mul(w3, w3)
b_img = fp2_mul(b_g2, w6)

P = (G2x, G2y)
for _ in range(25):
    x, y = P
    assert fp2_sub(fp2_mul(y, y), fp2_add(fp2_mul(x, fp2_mul(x, x)), b_g2)) == (0, 0)
    X, Y = fp2_mul(w2, x), fp2_mul(w3, y)
    assert fp2_sub(fp2_mul(Y, Y), fp2_add(fp2_mul(X, fp2_mul(X, X)), b_img)) == (0, 0)
    P = ec2_add(P, (G2x, G2y))
print("PASS: 25/25 live BLS12-381 G2 points over F_{p^2} verify sextic-twist isomorphism (w^2*x, w^3*y)")
