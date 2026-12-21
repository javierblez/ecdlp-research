import random

# Pure-Python 2D/3D Gauss-LLL lattice reduction recovering biased-nonce ECDSA private keys
# 64-bit prime order n, 3 signatures with 24-bit nonces (40-bit MSB bias)
n = 18446744073709551557  # prime < 2^64
B = 1 << 24  # nonce bound

def dot(u, v):
    return sum(a * b for a, b in zip(u, v))

def lll_reduce(basis):
    # Pure-Python exact integer/float Gram-Schmidt LLL (delta = 0.75)
    Bmat = [list(v) for v in basis]
    m = len(Bmat)
    def gs():
        ortho = []
        mu = [[0.0] * m for _ in range(m)]
        for i in range(m):
            v = [float(x) for x in Bmat[i]]
            for j in range(i):
                denom = dot(ortho[j], ortho[j])
                mu[i][j] = dot(v, ortho[j]) / denom if denom > 0 else 0.0
                v = [v[k] - mu[i][j] * ortho[j][k] for k in range(len(v))]
            ortho.append(v)
        return ortho, mu
    ortho, mu = gs()
    k = 1
    while k < m:
        for j in range(k - 1, -1, -1):
            if abs(mu[k][j]) > 0.5:
                q = round(mu[k][j])
                Bmat[k] = [Bmat[k][c] - q * Bmat[j][c] for c in range(len(Bmat[k]))]
                ortho, mu = gs()
        if dot(ortho[k], ortho[k]) >= (0.75 - mu[k][k - 1] ** 2) * dot(ortho[k - 1], ortho[k - 1]):
            k += 1
        else:
            Bmat[k], Bmat[k - 1] = Bmat[k - 1], Bmat[k]
            ortho, mu = gs()
            k = max(k - 1, 1)
    return Bmat

rng = random.Random(336801)
for _ in range(20):
    d_sec = rng.randrange(1, n)
    # Generate 3 biased-nonce ECDSA signatures: s_i * k_i = z_i + r_i * d_sec (mod n)
    t_vals, u_vals = [], []
    for _ in range(3):
        k_i = rng.randrange(1, B)
        r_i = rng.randrange(1, n)
        z_i = rng.randrange(1, n)
        s_i = ((z_i + r_i * d_sec) * pow(k_i, -1, n)) % n
        inv_s = pow(s_i, -1, n)
        t_i = (r_i * inv_s) % n
        u_i = (-z_i * inv_s) % n
        # k_i == t_i * d_sec - u_i (mod n)
        assert (t_i * d_sec - u_i) % n == k_i
        t_vals.append(t_i)
        u_vals.append(u_i)
    # Build 5-dim Kannan embedding HNP lattice (scaled by 1):
    # Rows: [n,0,0,0,0], [0,n,0,0,0], [0,0,n,0,0], [t0,t1,t2, B/n -> scale by n!], [u0,u1,u2,0,B]
    # Scale first 3 cols by n, col 3 by B, col 4 by B*n? Simpler: integer-scaled lattice:
    # v_target = (k0*n, k1*n, k2*n, d*B, B*n) -> no, keep scale = 1 on first 3 cols, use denominator-free:
    # Multiply row 3 by 1 with col3 = 1 (since B << n, wait: d*1 ~ n >> B, so scale first 3 cols by n and col3 by B!)
    basis = [
        [n * n, 0, 0, 0, 0],
        [0, n * n, 0, 0, 0],
        [0, 0, n * n, 0, 0],
        [t_vals[0] * n, t_vals[1] * n, t_vals[2] * n, B, 0],
        [-u_vals[0] * n, -u_vals[1] * n, -u_vals[2] * n, 0, B * n],
    ]
    red = lll_reduce(basis)
    found = False
    for v in red:
        if abs(v[4]) == B * n:
            sgn = 1 if v[4] == B * n else -1
            cand = (sgn * v[3] // B) % n
            if cand == d_sec:
                found = True
                break
    assert found

print("PASS: HNP Kannan-embedding LLL attack recovered 20/20 64-bit biased-nonce ECDSA private keys.")
