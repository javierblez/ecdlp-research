"""Fresh self-contained folded Pollard walk engine for T-1968.

Canonical-representative fold classes:
  A=2 (negation): orbit {W, -W}; representative chosen with even y.
  A=6 (j=0 order-6 fold): orbit {(zeta^j x, +-y)}; representative chosen with
      minimal x among {x, zeta x, zeta^2 x} and even y.
Jump index = splitmix64(x_rep) mod J (J a power of two).
Escape jumps live in a separate off-table list of E=16 random curve points;
the index (i0+1) mod E is a deterministic function of the current fold class
(through its jump index i0), hence class-functional (x-free).
All arithmetic is Python stdlib only.
"""
import json
import math

M64 = (1 << 64) - 1
G64 = 0x9E3779B97F4A7C15
C_J = 0x4A554D505441424C  # jump-table domain separator
C_E = 0x4553434150453136  # escape-table domain separator
C_S = 0x5354415254303031  # start-point domain separator
E_ESC = 16
ESCAPE_MASK = E_ESC - 1


def sm_mix(z):
    z &= M64
    z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
    z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
    return (z ^ (z >> 31)) & M64


def next64(state):
    state = (state + G64) & M64
    return state, sm_mix(state)


def is_prime(n):
    if n < 2:
        return False
    small = (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37)
    for p in small:
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while d % 2 == 0:
        d //= 2
        s += 1
    for a in (2, 325, 9375, 28178, 450775, 9780504, 1795265022):
        if a % n == 0:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = x * x % n
            if x == n - 1:
                break
        else:
            return False
    return True


def sqrt_mod(rhs, p):
    # All primes used here satisfy p = 3 mod 4.
    y = pow(rhs, (p + 1) // 4, p)
    return y if y * y % p == rhs % p else None


def pt_add(P, Q, a, p):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2:
        if (y1 + y2) % p == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow((2 * y1) % p, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def pt_mul(k, P, a, p):
    R = None
    Q = P
    while k:
        if k & 1:
            R = pt_add(R, Q, a, p)
        Q = pt_add(Q, Q, a, p)
        k >>= 1
    return R


def on_curve(P, a, b, p):
    if P is None:
        return True
    x, y = P
    return (y * y - (x * x * x + a * x + b)) % p == 0


def isqrt_ceil(n):
    r = math.isqrt(n)
    return r if r * r == n else r + 1


def find_order_if_prime(p, a, b, kind, rng_state):
    """Pick a random point P on E and use BSGS in the Hasse interval to find
    n = p+1+k with [n]P = O.  If n is prime, Hasse's bound (n > 2*sqrt(p),
    which holds for all p > 3) forces #E = n.  Returns (n, P) or None."""
    # random point
    P = None
    while P is None:
        rng_state, z = next64(rng_state)
        x = z % p
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            P = (x, y)
    K = 2 * math.isqrt(p) + 2
    B = isqrt_ceil(2 * K) + 1
    # baby table [j]P, j=0..B-1
    table = {}
    Qj = None
    for j in range(B):
        table[(Qj[0], Qj[1]) if Qj is not None else None] = j
        Qj = pt_add(Qj, P, a, p)
    # R = [K - (p+1)] P = [K]P - [p+1]P ; seek [iB+j]P = R
    neg_p1 = pt_mul(p + 1, P, a, p)
    if neg_p1 is not None:
        neg_p1 = (neg_p1[0], (-neg_p1[1]) % p)
    R = pt_add(pt_mul(K, P, a, p), neg_p1, a, p)
    step = pt_mul(B, P, a, p)
    if step is not None:
        step = (step[0], (-step[1]) % p)
    G = R
    n_steps = 2 * K // B + 2
    for i in range(n_steps + 1):
        key = (G[0], G[1]) if G is not None else None
        if key in table:
            kp = i * B + table[key]
            k = kp - K
            if -K <= k <= K:
                n = p + 1 + k
                if n > 0 and is_prime(n):
                    assert pt_mul(n, P, a, p) is None
                    return n, P
                # Even if n is composite, this P may have order n or a
                # divisor; only prime order is accepted.
        G = pt_add(G, step, a, p)
    return None


def curve_ok(c):
    p, a, b, r = c['p'], c['a'], c['b'], c['r']
    if not (is_prime(p) and is_prime(r)):
        return False
    if (4 * a * a * a + 27 * b * b) % p == 0:
        return False
    P = (c['P'][0], c['P'][1])
    if not on_curve(P, a, b, p):
        return False
    if pt_mul(r, P, a, p) is not None:
        return False
    if c['A'] == 6:
        z = c.get('zeta')
        if z is None or z % p == 1 or pow(z, 3, p) != 1:
            return False
        if a % p != 0:
            return False
    # Exact order certificate: BSGS must find the same prime in Hasse interval.
    seed = curve_seed(c['kind'], c['bits'], c['idx'])
    found = find_order_if_prime(p, a, b, c['kind'], seed ^ 0x1234567)
    if found is None or found[0] != r:
        return False
    return True


def curve_seed(kind, bits, idx):
    import hashlib
    h = hashlib.sha256(('T1968-curve|%s|%d|%d' % (kind, bits, idx)).encode()).digest()
    return int.from_bytes(h[:8], 'big')


def gen_curve(kind, bits, idx):
    """Deterministic certified prime-order curve near 2^bits."""
    seed = curve_seed(kind, bits, idx)
    st = sm_mix(seed)
    lo = (1 << (bits - 1)) + (1 << (bits - 3))  # top quarter below 2^bits
    span = (1 << bits) - lo
    attempt = 0
    while True:
        attempt += 1
        st, z = next64(st)
        c0 = lo + (z % span)
        # enforce prime congruent 3 mod 4 (A=2) or 7 mod 12 (A=6)
        if kind == 'a2':
            p = c0 | 3
        else:
            p = c0 - ((c0 - 7) % 12)
        # next prime >= p with required congruence
        if kind == 'a2':
            while not (is_prime(p) and p % 4 == 3):
                p += 4
        else:
            while not is_prime(p):
                p += 12
        # random coefficients
        st, z = next64(st)
        if kind == 'a2':
            a = 1 + (z % (p - 1))
            st, z = next64(st)
            b = 1 + (z % (p - 1))
            if (4 * a * a * a + 27 * b * b) % p == 0:
                continue
            zeta = None
        else:
            a = 0
            st, z = next64(st)
            b = 1 + (z % (p - 1))
            zeta = None
            for _ in range(50):
                st, zz = next64(st)
                g = 2 + (zz % (p - 3))
                zeta = pow(g, (p - 1) // 3, p)
                if zeta != 1:
                    break
            if zeta is None or zeta == 1 or pow(zeta, 3, p) != 1:
                continue
        res = find_order_if_prime(p, a, b, kind, st ^ (attempt * 0x9E3779B97F4A7C15))
        if res is None:
            continue
        r, P = res
        c = {
            'id': '%s_%d_%02d' % (kind, bits, idx),
            'kind': kind, 'A': 2 if kind == 'a2' else 6,
            'bits': bits, 'idx': idx,
            'p': p, 'a': a, 'b': b, 'r': r,
            'zeta': zeta,
            'P': [P[0], P[1]],
        }
        return c


def draw_point(state, p, a, b):
    """Draw a random curve point from splitmix64 stream (calls next64)."""
    while True:
        state, z = next64(state)
        x = z % p
        rhs = (x * x * x + a * x + b) % p
        y = sqrt_mod(rhs, p)
        if y is not None and y != 0:
            return state, (x, y)


def canon_xy(x, y, A, p, zeta=0, zeta2=0):
    if y & 1:
        y = p - y
    if A == 6:
        x2 = zeta * x % p
        x3 = zeta2 * x % p
        if x2 < x:
            x = x2
        if x3 < x:
            x = x3
    return x, y


def derive_seed(A, bits, J, trial_idx):
    """Trial seed is a function of (A, bits, J, trial_idx) only, independent of
    W and of the escape flag, so all escape windows and the escape-free
    baseline are paired on the same curve, jump table and start class."""
    import hashlib
    h = hashlib.sha256(('T1968-trial|A%d|%d|%d|%d' % (A, bits, J, trial_idx)).encode()).digest()
    return int.from_bytes(h[:8], 'big')


def build_trial_tables(curve, A, J, trial_idx, need_escape=True):
    """Deterministically build (jx,jy, ex,ey, x0,y0) from the trial seed."""
    p, a, b = curve['p'], curve['a'], curve['b']
    zeta = curve.get('zeta') or 0
    zeta2 = zeta * zeta % p if A == 6 else 0
    seed = derive_seed(A, curve['bits'], J, trial_idx)
    st = sm_mix(seed ^ C_J)
    jx = [0] * J
    jy = [0] * J
    for i in range(J):
        st, (xj, yj) = draw_point(st, p, a, b)
        jx[i] = xj
        jy[i] = yj
    ex = [0] * E_ESC
    ey = [0] * E_ESC
    if need_escape:
        st = sm_mix(seed ^ C_E)
        for i in range(E_ESC):
            st, (xe, ye) = draw_point(st, p, a, b)
            ex[i] = xe
            ey[i] = ye
    st = sm_mix(seed ^ C_S)
    st, (x0, y0) = draw_point(st, p, a, b)
    x0, y0 = canon_xy(x0, y0, A, p, zeta, zeta2)
    return jx, jy, ex, ey, x0, y0


def simulate_trial(curve, W, trial_idx, escape=True, max_steps=None, need_rows=False):
    """Run one trial.  W is the escape window (periods <= W are escaped);
    escape=False is the escape-free baseline (W ignored).
    Returns dict with died, death_step (0 if survived), period, escapes,
    steps, cap.  If need_rows, also returns the per-trial history summary
    fields used by the packed data format."""
    A = curve['A']
    p, a, b = curve['p'], curve['a'], curve['b']
    J = simulate_trial.J
    zeta = curve.get('zeta') or 0
    zeta2 = zeta * zeta % p if A == 6 else 0
    jx, jy, ex, ey, x, y = build_trial_tables(curve, A, J, trial_idx, need_escape=True)
    cap = 200 * A * J if max_steps is None else max_steps
    B = p.bit_length()
    mask = J - 1
    E_mask = ESCAPE_MASK
    visited = {}
    key = (x << B) | y
    visited[key] = 0
    t = 0
    escapes = 0
    died = False
    death_step = 0
    period = 0
    getv = visited.get
    sm = sm_mix
    if A == 2:
        while t < cap:
            # splitmix64(x) & (J-1)
            z = (x + G64) & M64
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
            z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
            i = (z ^ (z >> 31)) & mask
            xj = jx[i]
            yj = jy[i]
            if x == xj:
                if y == yj:
                    lam = (3 * x * x + a) * pow((2 * y) % p, -1, p) % p
                else:
                    # W = -J_i: sum is O (probability ~1/r per step)
                    xe = ex[(i + 1) & E_mask]
                    ye = ey[(i + 1) & E_mask]
                    xn, yn = canon_xy(xe, ye, 2, p)
                    key = (xn << B) | yn
                    prev = getv(key)
                    t += 1
                    if prev is None:
                        visited[key] = t
                        x = xn
                        y = yn
                        continue
                    # fall through to repeat handling with candidate
                    L = t - prev
                    if (not escape) or L > W:
                        died = True
                        death_step = t
                        period = L
                        break
                    # escape from rare O event: use next off-table jump
                    continue
            else:
                lam = (yj - y) * pow(xj - x, -1, p) % p
            xn = (lam * lam - x - xj) % p
            yn = (lam * (x - xn) - y) % p
            if yn & 1:
                yn = p - yn
            key = (xn << B) | yn
            prev = getv(key)
            t += 1
            if prev is None:
                visited[key] = t
                x = xn
                y = yn
                continue
            L = t - prev
            if (not escape) or L > W:
                died = True
                death_step = t
                period = L
                break
            # Escape: add an off-table jump to the candidate.  The table index
            # (i+1) mod E is a deterministic function of the current class.
            e = (i + 1) & E_mask
            guard = 0
            while True:
                xe = ex[e]
                ye = ey[e]
                if xn == xe:
                    if yn == ye:
                        lam2 = (3 * xn * xn + a) * pow((2 * yn) % p, -1, p) % p
                    else:
                        guard += 1
                        e = (e + 1) & E_mask
                        if guard > 4:
                            break
                        continue
                else:
                    lam2 = (ye - yn) * pow(xe - xn, -1, p) % p
                xz = (lam2 * lam2 - xn - xe) % p
                yz = (lam2 * (xn - xz) - yn) % p
                if yz & 1:
                    yz = p - yz
                keyz = (xz << B) | yz
                if getv(keyz) is not None and guard < 4:
                    # Extremely rare escape landing on a visited class: try a
                    # different off-table jump, still class-functional (shift).
                    guard += 1
                    e = (e + 1) & E_mask
                    continue
                break
            escapes += 1
            visited[keyz] = t
            x = xz
            y = yz
        # end while
    else:
        # A == 6
        while t < cap:
            z = (x + G64) & M64
            z = ((z ^ (z >> 30)) * 0xBF58476D1CE4E5B9) & M64
            z = ((z ^ (z >> 27)) * 0x94D049BB133111EB) & M64
            i = (z ^ (z >> 31)) & mask
            xj = jx[i]
            yj = jy[i]
            if x == xj:
                if y == yj:
                    lam = (3 * x * x + a) * pow((2 * y) % p, -1, p) % p
                else:
                    xe = ex[(i + 1) & E_mask]
                    ye = ey[(i + 1) & E_mask]
                    xn, yn = canon_xy(xe, ye, 2, p)
                    key = (xn << B) | yn
                    prev = getv(key)
                    t += 1
                    if prev is None:
                        visited[key] = t
                        x = xn
                        y = yn
                        continue
                    L = t - prev
                    if (not escape) or L > W:
                        died = True
                        death_step = t
                        period = L
                        break
                    continue
            else:
                lam = (yj - y) * pow(xj - x, -1, p) % p
            xn = (lam * lam - x - xj) % p
            yn = (lam * (x - xn) - y) % p
            if yn & 1:
                yn = p - yn
            # canonical x under cube-root automorphism
            x2 = zeta * xn % p
            x3 = zeta2 * xn % p
            if x2 < xn:
                xn = x2
            if x3 < xn:
                xn = x3
            key = (xn << B) | yn
            prev = getv(key)
            t += 1
            if prev is None:
                visited[key] = t
                x = xn
                y = yn
                continue
            L = t - prev
            if (not escape) or L > W:
                died = True
                death_step = t
                period = L
                break
            e = (i + 1) & E_mask
            guard = 0
            # candidate canonical point before escape is (xn, yn); note xn was
            # replaced by the minimal-x orbit member, yn has the right parity.
            while True:
                xe = ex[e]
                ye = ey[e]
                if xn == xe:
                    if yn == ye:
                        lam2 = (3 * xn * xn + a) * pow((2 * yn) % p, -1, p) % p
                    else:
                        guard += 1
                        e = (e + 1) & E_mask
                        if guard > 4:
                            break
                        continue
                else:
                    lam2 = (ye - yn) * pow(xe - xn, -1, p) % p
                xz = (lam2 * lam2 - xn - xe) % p
                yz = (lam2 * (xn - xz) - yn) % p
                if yz & 1:
                    yz = p - yz
                xz2 = zeta * xz % p
                xz3 = zeta2 * xz % p
                if xz2 < xz:
                    xz = xz2
                if xz3 < xz:
                    xz = xz3
                keyz = (xz << B) | yz
                if getv(keyz) is not None and guard < 4:
                    guard += 1
                    e = (e + 1) & E_mask
                    continue
                break
            escapes += 1
            visited[keyz] = t
            x = xz
            y = yz
        # end while
    steps = death_step if died else cap
    return {
        'died': 1 if died else 0,
        'death_step': death_step if died else 0,
        'period': period if died else 0,
        'escapes': escapes,
        'steps': steps,
        'cap': cap,
    }


simulate_trial.J = 64  # default; runner sets simulate_trial.J before calls


def run_job(args):
    """Worker entry: args = (curve, J, W, escape_flag, trial_indices, max_steps)"""
    curve, J, W, escape, indices, max_steps = args
    simulate_trial.J = J
    out = []
    for idx in indices:
        r = simulate_trial(curve, W, idx, escape=escape, max_steps=max_steps)
        out.append((idx, r['died'], r['death_step'], r['period'], r['escapes'], r['steps']))
    return (curve['id'], J, W, escape, out)


if __name__ == '__main__':
    print('foldwalk module: import and use run_grid.py')
