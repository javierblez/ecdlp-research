#!/usr/bin/env python3
"""T-10218: mixed additive-field / group-character sums on prime-order curves.

Deterministic pure-Python experiment.  For six prime-order short-Weierstrass
curves E/F_p : y^2 = x^3 + a*x + b with p in [250,1200], both positive and
negative Frobenius traces t = p + 1 - r, and prime group order r, it:

1. certifies primality of p and r, curve discriminant != 0, and finds the
   minimal-x generator G with [r]G = O;
2. for 10 deterministic nonzero additive frequencies u per curve computes
   S(u,xi) = sum_{k=1}^{r-1} exp(2*pi*i*(u*x([k]G)/p + xi*k/r)) for all
   xi in {0,...,r-1} by an exact-length Bluestein DFT;
3. checks S(u,r-xi) = S(u,xi), Parseval sum_xi |S(u,xi)|^2 = r*(r-1), and
   the Bombieri-Weil bound |S(u,0)| <= 2*sqrt(p);
4. compares the Gumbel-normalized maximum statistic
   Z(u) = (max_{1<=xi<=h} |S(u,xi)|^2/r - log(h) - gamma)/(pi/sqrt(6)),
   h = (r-1)/2, against a seeded random-pairing control with 20 permutations
   of the h distinct x-coordinates per curve and the same 10 frequencies.

Final line is a scalar-only JSON object.
"""
import cmath
import json
import math
import random
import time

GAMMA = 0.5772156649015329
GUMBEL_SCALE = math.pi / math.sqrt(6.0)


def is_prime(n):
    if n < 2:
        return False
    if n % 2 == 0:
        return n == 2
    d = 3
    while d * d <= n:
        if n % d == 0:
            return False
        d += 2
    return True


def legendre(a, p):
    a %= p
    if a == 0:
        return 0
    return 1 if pow(a, (p - 1) // 2, p) == 1 else -1


def count_points(p, a, b):
    total = 0
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        total += legendre(rhs, p)
    return p + 1 + total


def point_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, p - 2, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, p - 2, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def scalar_mul(k, P, p, a):
    R = None
    Q = P
    while k:
        if k & 1:
            R = point_add(R, Q, p, a)
        Q = point_add(Q, Q, p, a)
        k >>= 1
    return R


def find_minimal_x_generator(p, a, b):
    squares = {}
    for y in range((p - 1) // 2 + 1):
        squares.setdefault((y * y) % p, y)
    for x in range(p):
        rhs = (x * x * x + a * x + b) % p
        if rhs in squares:
            return (x, squares[rhs])
    return None


# --- Radix-2 FFT and Bluestein arbitrary-length DFT ---

def fft(a, invert=False):
    n = len(a)
    j = 0
    for i in range(1, n):
        bit = n >> 1
        while j & bit:
            j ^= bit
            bit >>= 1
        j ^= bit
        if i < j:
            a[i], a[j] = a[j], a[i]
    length = 2
    sign = 1.0 if invert else -1.0
    while length <= n:
        ang = sign * 2.0 * math.pi / length
        wlen = complex(math.cos(ang), math.sin(ang))
        half = length >> 1
        for start in range(0, n, length):
            w = 1.0 + 0.0j
            end = start + half
            for i in range(start, end):
                u = a[i]
                v = a[i + half] * w
                a[i] = u + v
                a[i + half] = u - v
                w *= wlen
        length <<= 1
    if invert:
        inv_n = 1.0 / n
        for i in range(n):
            a[i] *= inv_n


class BluesteinDFT:
    def __init__(self, n):
        self.n = n
        m = 1
        while m < 2 * n - 1:
            m <<= 1
        self.m = m
        self.chirp = [
            cmath.exp(-1j * math.pi * (k * k % (2 * n)) / n)
            for k in range(n)
        ]
        b = [0j] * m
        b[0] = self.chirp[0].conjugate()
        for k in range(1, n):
            val = self.chirp[k].conjugate()
            b[k] = val
            b[m - k] = val
        fft(b, False)
        self.b_fft = b

    def transform(self, seq):
        n = self.n
        m = self.m
        a = [0j] * m
        chirp = self.chirp
        for k in range(n):
            a[k] = seq[k] * chirp[k]
        fft(a, False)
        b_fft = self.b_fft
        for k in range(m):
            a[k] *= b_fft[k]
        fft(a, True)
        return [a[k] * chirp[k] for k in range(n)]


def character_sums(xs, p, u, dft):
    """Return S(u, xi) for xi=0..r-1 given xs[0..r-1], xs[0] unused."""
    r = len(xs)
    seq = [0j] * r
    angles = [2.0 * math.pi * u * xs[k] / p for k in range(r)]
    # direct complex exponential table from exact coordinate values
    unit = cmath.exp(1j * 2.0 * math.pi * u / p)
    for k in range(1, r):
        # use pow only via recurrence over x value? x arbitrary; use cmath.exp
        seq[k] = cmath.exp(1j * angles[k])
    X = dft.transform(seq)
    # S(xi) = X[(r-xi) mod r] because X[t] = sum seq[k] exp(-2pi i t k/r)
    return [X[(r - xi) % r] for xi in range(r)], unit


def z_statistic(S, r):
    h = (r - 1) // 2
    peak = max(abs(S[xi]) ** 2 for xi in range(1, h + 1))
    return (peak / r - math.log(h) - GAMMA) / GUMBEL_SCALE


def cell_z_from_xs(xs, p, r, frequencies, dft):
    vals = []
    for u in frequencies:
        S, _unit = character_sums(xs, p, u, dft)
        vals.append(z_statistic(S, r))
    return vals


def mean(xs):
    return sum(xs) / len(xs)


def sample_std(xs):
    m = mean(xs)
    return math.sqrt(sum((x - m) ** 2 for x in xs) / (len(xs) - 1))


def welch_z(a, b):
    ma, mb = mean(a), mean(b)
    va, vb = sample_std(a) ** 2, sample_std(b) ** 2
    se = math.sqrt(va / len(a) + vb / len(b))
    if se == 0.0:
        return 0.0
    return (ma - mb) / se


def pearson(x, y):
    mx, my = mean(x), mean(y)
    cov = sum((a - mx) * (b - my) for a, b in zip(x, y))
    vx = sum((a - mx) ** 2 for a in x)
    vy = sum((b - my) ** 2 for b in y)
    if vx == 0.0 or vy == 0.0:
        return 0.0
    return cov / math.sqrt(vx * vy)


def main():
    t0 = time.perf_counter()
    # (p, a, b, r) selected deterministically; every field is certified below.
    curve_specs = [
        (257, 1, 7, 281),     # t = -23
        (401, 1, 16, 379),    # t = +23
        (601, 1, 14, 601),    # t = +1
        (809, 1, 16, 821),    # t = -11
        (1009, 1, 14, 1013),  # t = -3
        (1193, 1, 25, 1231),  # t = -37
    ]

    violations = 0
    curve_records = []
    s_checks = 0
    max_parseval_rel = 0.0
    max_symmetry_abs = 0.0
    max_weil_ratio = 0.0

    empirical_z = []
    control_z = []
    cell_records = []
    max_cell_pearson = 0.0
    all_p_prime = True
    all_r_prime = True
    all_generator = True

    for (p, a, b, r) in curve_specs:
        disc = (4 * a * a * a + 27 * b * b) % p
        pp = is_prime(p)
        rp = is_prime(r)
        all_p_prime = all_p_prime and pp
        all_r_prime = all_r_prime and rp
        if not pp or not rp or disc == 0:
            violations += 1
        r_count = count_points(p, a, b)
        if r_count != r:
            violations += 1
        G = find_minimal_x_generator(p, a, b)
        if G is None:
            all_generator = False
            violations += 1
            continue
        rG = scalar_mul(r, G, p, a)
        if rG is not None:
            all_generator = False
            violations += 1
        if G is None:
            violations += 1
        trace = p + 1 - r
        # Compute x([k]G) for k=1..r-1 and check symmetry x([r-k]G)=x([k]G).
        xs = [0] * r
        P = G
        for k in range(1, r):
            xs[k] = P[0]
            P = point_add(P, G, p, a)
        if P is not None:
            violations += 1
        for k in range(1, (r - 1) // 2 + 1):
            if xs[k] != xs[r - k]:
                violations += 1
        dft = BluesteinDFT(r)
        h = (r - 1) // 2
        distinct_xs = len(set(xs[1:h + 1]))
        if distinct_xs != h:
            violations += 1

        # Deterministic distinct nonzero frequencies spread across F_p^*.
        frequencies = [1 + (j * (p - 1)) // 11 for j in range(10)]
        # ensure 10 distinct nonzero in 1..p-1
        if len(set(frequencies)) != 10 or any(u <= 0 or u >= p for u in frequencies):
            violations += 1

        curve_emp = []
        for ui, u in enumerate(frequencies):
            S, _unit = character_sums(xs, p, u, dft)
            s_checks += 1
            # symmetry
            sym = max(abs(S[xi] - S[(r - xi) % r]) for xi in range(r))
            max_symmetry_abs = max(max_symmetry_abs, sym)
            if sym > 1e-7 * math.sqrt(r):
                violations += 1
            # Parseval
            parseval = sum(abs(v) ** 2 for v in S)
            expected = r * (r - 1)
            rel = abs(parseval - expected) / expected
            max_parseval_rel = max(max_parseval_rel, rel)
            if rel >= 1e-7:
                violations += 1
            # Weil bound at xi=0
            weil = abs(S[0])
            bound = 2.0 * math.sqrt(p)
            max_weil_ratio = max(max_weil_ratio, weil / bound)
            if weil > bound * (1.0 + 1e-9):
                violations += 1
            z = z_statistic(S, r)
            empirical_z.append(z)
            curve_emp.append(z)
            cell_records.append({
                'p': p, 'r': r, 'u': u, 'Z': z,
                'weil_ratio': weil / bound,
                'parseval_rel_err': rel,
            })

        # Seed deterministic random-pairing null model.
        seed = 10400 + 100003 * p + 101 * 10
        rng = random.Random(seed)
        base_xs = xs[1:h + 1]
        for perm_i in range(20):
            perm = base_xs[:]
            rng.shuffle(perm)
            xs_ctrl = [0] * r
            for idx in range(h):
                xval = perm[idx]
                xs_ctrl[idx + 1] = xval
                xs_ctrl[r - 1 - idx] = xval
            zs_ctrl = cell_z_from_xs(xs_ctrl, p, r, frequencies, dft)
            control_z.extend(zs_ctrl)

        # Pearson correlation between m=1..10 and Z(u_m) within this curve.
        ms = list(range(1, 11))
        rcorr = pearson(ms, curve_emp)
        if abs(rcorr) > max_cell_pearson:
            max_cell_pearson = abs(rcorr)
        curve_records.append({
            'p': p, 'a': a, 'b': b, 'r': r, 'trace': trace,
            'generator': G, 'distinct_x': distinct_xs,
            'mean_Z': mean(curve_emp), 'max_abs_Z': max(abs(v) for v in curve_emp),
            'pearson_m_Z': rcorr,
        })

    # Pooled empirical and control statistics.
    emp_mean = mean(empirical_z)
    emp_std = sample_std(empirical_z)
    emp_max_abs = max(abs(v) for v in empirical_z)
    ctrl_mean = mean(control_z)
    ctrl_std = sample_std(control_z)
    ctrl_max_abs = max(abs(v) for v in control_z)
    wz = welch_z(empirical_z, control_z)
    # Stouffer-style pooled comparison of mean Z against standard normal width.
    stouffer = emp_mean / (1.0 / math.sqrt(len(empirical_z)))
    all_z = empirical_z + control_z
    pooled_mean = mean(all_z)
    pooled_std = sample_std(all_z)
    pooled_max_abs = max(abs(v) for v in all_z)

    runtime = time.perf_counter() - t0
    if runtime >= 90.0:
        violations += 1

    result = {
        'ok': violations == 0,
        'curve_count': len(curve_specs),
        'curve_p_min': min(c[0] for c in curve_specs),
        'curve_p_max': max(c[0] for c in curve_specs),
        'positive_trace_curves': sum(1 for c in curve_specs if c[0] + 1 - c[3] > 0),
        'negative_trace_curves': sum(1 for c in curve_specs if c[0] + 1 - c[3] < 0),
        'all_p_prime': all_p_prime,
        'all_r_prime': all_r_prime,
        'all_generator_order_r': all_generator,
        'curve_cells': s_checks,
        'control_cells': len(control_z),
        'weil_violations': sum(1 for c in cell_records if c['weil_ratio'] > 1.0 + 1e-9),
        'max_weil_ratio': max_weil_ratio,
        'max_parseval_rel_err': max_parseval_rel,
        'max_symmetry_abs_err': max_symmetry_abs,
        'empirical_mean_Z': emp_mean,
        'empirical_std_Z': emp_std,
        'empirical_max_abs_Z': emp_max_abs,
        'control_mean_Z': ctrl_mean,
        'control_std_Z': ctrl_std,
        'control_max_abs_Z': ctrl_max_abs,
        'welch_z': wz,
        'stouffer_Z': stouffer,
        'pooled_mean_Z': pooled_mean,
        'pooled_std_Z': pooled_std,
        'pooled_max_abs_Z': pooled_max_abs,
        'max_cell_pearson_abs_r': max_cell_pearson,
        'violations': violations,
        'runtime_s': runtime,
    }
    # Human-readable diagnostics to stdout before the final scalar JSON line.
    for rec in curve_records:
        print('curve', rec)
    print('cells', len(cell_records), 'empirical Z sample n=', len(empirical_z))
    print('ECDLP_RESULT_JSON: ' + json.dumps(result, sort_keys=True))


if __name__ == '__main__':
    main()
