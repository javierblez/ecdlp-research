#!/usr/bin/env python3
"""T-11048: Quadratic vs cubic-residue x-coordinate additive energy and Cayley
spectral radius against symmetric controls on six prime-order curves.

Pure stdlib deterministic script using Bluestein FFT for exact real cosine DFT
of symmetric indicator subsets. For each curve E_i/F_pi with p_i == 1 mod 3
and prime order r_i:
  * certify p,r prime, nonsingular, r != p, exact point count = r;
  * pick lexicographically smallest nonzero generator P;
  * build A_QR and A_CR subsets of {1..r-1} from x([k]P)^((p-1)/2)==1 and
    x([k]P)^((p-1)/3)==1, verify exact inversion symmetry;
  * compute Parseval identity, E2, lambda for A_QR/A_CR;
  * draw M=200 exact-size random symmetric controls per subset, seeded;
  * report per-curve means, sample standard deviations, z-scores, and four
    Stouffer pooled Z-scores against threshold <= -3.0.

Final stdout line: ECDLP_RESULT_JSON: <flat scalar JSON>.
"""
import cmath
import json
import math
import random

CURVES = [
    ("E1", 409, 2, 13, 379),
    ("E2", 541, 1, 7, 577),
    ("E3", 673, 5, 12, 701),
    ("E4", 829, 1, 7, 809),
    ("E5", 991, 1, 8, 967),
    ("E6", 1153, 1, 4, 1193),
]
M_CONTROLS = 200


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


def mod_sqrt(n, p):
    n %= p
    if n == 0:
        return 0
    if pow(n, (p - 1) // 2, p) != 1:
        return None
    if p % 4 == 3:
        return pow(n, (p + 1) // 4, p)
    q = p - 1
    s = 0
    while q % 2 == 0:
        q //= 2
        s += 1
    z = 2
    while pow(z, (p - 1) // 2, p) != p - 1:
        z += 1
    m = s
    c = pow(z, q, p)
    t = pow(n, q, p)
    rr = pow(n, (q + 1) // 2, p)
    while t != 1:
        i = 1
        tt = t * t % p
        while tt != 1:
            tt = tt * tt % p
            i += 1
        b = pow(c, 1 << (m - i - 1), p)
        rr = rr * b % p
        c = b * b % p
        t = t * c % p
        m = i
    return rr


def ec_add(P, Q, p, a):
    if P is None:
        return Q
    if Q is None:
        return P
    x1, y1 = P
    x2, y2 = Q
    if x1 == x2 and (y1 + y2) % p == 0:
        return None
    if x1 == x2:
        if y1 == 0:
            return None
        lam = (3 * x1 * x1 + a) * pow(2 * y1, -1, p) % p
    else:
        lam = (y2 - y1) * pow((x2 - x1) % p, -1, p) % p
    x3 = (lam * lam - x1 - x2) % p
    y3 = (lam * (x1 - x3) - y1) % p
    return (x3, y3)


def ec_mul(k, P, p, a):
    R = None
    A = P
    while k:
        if k & 1:
            R = ec_add(R, A, p, a)
        A = ec_add(A, A, p, a)
        k >>= 1
    return R


def point_count(p, a, b):
    chi = [-1] * p
    chi[0] = 0
    for y in range(1, (p + 1) // 2):
        chi[y * y % p] = 1
    s = 0
    for x in range(p):
        s += chi[(x * x % p * x + a * x + b) % p]
    return p + 1 + s


def smallest_point(p, a, b):
    for x in range(p):
        rhs = (x * x % p * x + a * x + b) % p
        y = mod_sqrt(rhs, p)
        if y is not None:
            return (x, min(y, (-y) % p))
    return None


# --------------------------- FFT / Bluestein -------------------------------
_FFT_PLANS = {}


def fft_plan(N):
    if N in _FFT_PLANS:
        return _FFT_PLANS[N]
    bits = N.bit_length() - 1
    rev = [0] * N
    for i in range(N):
        x = i
        r = 0
        for _ in range(bits):
            r = (r << 1) | (x & 1)
            x >>= 1
        rev[i] = r
    tw = []
    length = 2
    while length <= N:
        half = length // 2
        w = [cmath.exp(-2j * math.pi * k / length) for k in range(half)]
        tw.append(w)
        length *= 2
    _FFT_PLANS[N] = (rev, tw)
    return rev, tw


def fft(a, rev, tw):
    N = len(a)
    a = [a[rev[i]] for i in range(N)]
    length = 2
    stage = 0
    while length <= N:
        half = length // 2
        w = tw[stage]
        for i in range(0, N, length):
            base = i
            for j in range(half):
                u = a[base + j]
                v = a[base + j + half] * w[j]
                a[base + j] = u + v
                a[base + j + half] = u - v
        length <<= 1
        stage += 1
    return a


def ifft(a, rev, tw):
    N = len(a)
    c = [x.conjugate() for x in a]
    y = fft(c, rev, tw)
    return [x.conjugate() / N for x in y]


class BluesteinDFT:
    def __init__(self, r):
        self.r = r
        N = 1
        while N < 2 * r - 1:
            N <<= 1
        self.N = N
        self.rev, self.tw = fft_plan(N)
        self.chirp = [cmath.exp(-1j * math.pi * n * n / r)
                      for n in range(r)]
        # convolution kernel h[k]=exp(+pi i k^2/r), circular length N
        H = [0j] * N
        H[0] = 1.0 + 0j
        for k in range(1, r):
            v = cmath.exp(1j * math.pi * k * k / r)
            H[k] = v
            H[N - k] = v
        self.Hfft = fft(H, self.rev, self.tw)

    def cosine_coeffs(self, subset):
        N = self.N
        r = self.r
        A = [0j] * N
        chirp = self.chirp
        for k in subset:
            A[k] = chirp[k]
        FA = fft(A, self.rev, self.tw)
        C = [FA[i] * self.Hfft[i] for i in range(N)]
        conv = ifft(C, self.rev, self.tw)
        half = (r - 1) // 2
        return [(chirp[m] * conv[m]).real for m in range(1, half + 1)]


def spectral_stats(cos_vals, S_size, r):
    # cos_vals are Fourier coeffs at m=1..(r-1)/2
    sum_sq = sum(v * v for v in cos_vals)
    sum_fourth = sum(v ** 4 for v in cos_vals)
    parseval = S_size * S_size + 2.0 * sum_sq
    expected = r * S_size
    rel = abs(parseval - expected) / expected if expected else 0.0
    E2 = (S_size ** 4 + 2.0 * sum_fourth) / r
    lam = max((abs(v) for v in cos_vals), default=0.0)
    return E2, lam, rel


def mean_sample_sd(vals):
    n = len(vals)
    m = sum(vals) / n
    var = sum((v - m) ** 2 for v in vals) / (n - 1)
    return m, math.sqrt(var)


def main():
    out = {
        "task": "T-11048",
        "curves_checked": len(CURVES),
        "M_controls": M_CONTROLS,
        "all_curves_certified": True,
        "all_inversion_symmetric": True,
        "parseval_max_rel_error": 0.0,
        "parseval_all_lt_1e_8": True,
        "structures_computed": 0,
        "total_controls": 0,
    }
    per_curve_z = {("QR", "E2"): [], ("QR", "lam"): [],
                   ("CR", "E2"): [], ("CR", "lam"): []}
    for (cname, p, a, b, r) in CURVES:
        cert = (is_prime(p) and is_prime(r) and p % 3 == 1 and p > 3
                and r != p and (4 * a ** 3 + 27 * b * b) % p != 0
                and point_count(p, a, b) == r)
        P = smallest_point(p, a, b)
        if P is None or ec_mul(r, P, p, a) is not None:
            cert = False
        out[f"{cname}_certified"] = bool(cert)
        if not cert:
            out["all_curves_certified"] = False
        # enumerate x([k]P) for k=1..r-1
        xvals = [None] * r
        cur = P
        for k in range(1, r):
            xvals[k] = cur[0]
            cur = ec_add(cur, P, p, a)
        Ssets = {}
        qr = set()
        cr = set()
        chiexp = (p - 1) // 2
        crexp = (p - 1) // 3
        for k in range(1, r):
            xv = xvals[k] % p
            if xv != 0:
                if pow(xv, chiexp, p) == 1:
                    qr.add(k)
                if pow(xv, crexp, p) == 1:
                    cr.add(k)
        Ssets["QR"] = qr
        Ssets["CR"] = cr
        dft = BluesteinDFT(r)
        half_r = (r - 1) // 2
        for label in ("QR", "CR"):
            S = Ssets[label]
            sym_ok = all((r - k) in S for k in S)
            if not sym_ok:
                out["all_inversion_symmetric"] = False
            S_size = len(S)
            S_plus = sorted(k for k in S if k <= half_r)
            if S_size % 2 != 0 or len(S_plus) * 2 != S_size:
                out["all_inversion_symmetric"] = False
            obs_cos = dft.cosine_coeffs(S)
            E2_obs, lam_obs, rel = spectral_stats(obs_cos, S_size, r)
            out["structures_computed"] += 1
            if rel > 1e-8:
                out["parseval_all_lt_1e_8"] = False
            if rel > out["parseval_max_rel_error"]:
                out["parseval_max_rel_error"] = rel
            # controls
            seed = 110480 + 1000 * int(cname[1:]) + (0 if label == "QR" else 1)
            rng = random.Random(seed)
            E2_ctrl = []
            lam_ctrl = []
            s = S_size // 2
            for _ in range(M_CONTROLS):
                Rp = rng.sample(range(1, half_r + 1), s)
                R = set(Rp) | {r - k for k in Rp}
                cvals = dft.cosine_coeffs(R)
                e2, la, _ = spectral_stats(cvals, 2 * s, r)
                E2_ctrl.append(e2)
                lam_ctrl.append(la)
                out["total_controls"] += 1
            muE, sdE = mean_sample_sd(E2_ctrl)
            muL, sdL = mean_sample_sd(lam_ctrl)
            zE = (E2_obs - muE) / sdE if sdE else 0.0
            zL = (lam_obs - muL) / sdL if sdL else 0.0
            per_curve_z[(label, "E2")].append(zE)
            per_curve_z[(label, "lam")].append(zL)
            pref = f"{cname}_{label}"
            out[f"{pref}_size"] = S_size
            out[f"{pref}_E2"] = round(E2_obs, 6)
            out[f"{pref}_E2_mean"] = round(muE, 6)
            out[f"{pref}_E2_sd"] = round(sdE, 6)
            out[f"{pref}_z_E2"] = round(zE, 6)
            out[f"{pref}_lambda"] = round(lam_obs, 6)
            out[f"{pref}_lambda_mean"] = round(muL, 6)
            out[f"{pref}_lambda_sd"] = round(sdL, 6)
            out[f"{pref}_z_lambda"] = round(zL, 6)
            out[f"{pref}_parseval_rel"] = rel
    for label in ("QR", "CR"):
        for stat in ("E2", "lam"):
            Zp = sum(per_curve_z[(label, stat)]) / math.sqrt(6.0)
            key = f"Zpool_{stat}_{label}"
            out[key] = round(Zp, 6)
            if stat == "E2":
                out[f"{label}_min_z_E2"] = round(
                    min(per_curve_z[(label, "E2")]), 6)
                out[f"{label}_max_z_E2"] = round(
                    max(per_curve_z[(label, "E2")]), 6)
            else:
                out[f"{label}_min_z_lam"] = round(
                    min(per_curve_z[(label, "lam")]), 6)
                out[f"{label}_max_z_lam"] = round(
                    max(per_curve_z[(label, "lam")]), 6)
    out["all_pooled_below_neg3"] = all(
        out[k] <= -3.0 for k in ("Zpool_E2_QR", "Zpool_lam_QR",
                                 "Zpool_E2_CR", "Zpool_lam_CR"))
    out["ok"] = bool(
        out["all_curves_certified"]
        and out["all_inversion_symmetric"]
        and out["parseval_all_lt_1e_8"]
        and out["structures_computed"] == 12
        and out["total_controls"] == 12 * M_CONTROLS)
    out["verdict"] = "supports" if out["all_pooled_below_neg3"] else "refutes"
    print("T-11048 QR/CR additive-energy and spectral-radius census")
    for label in ("QR", "CR"):
        for stat in ("E2", "lam"):
            print(f"{label} {stat}: Zpool={out[f'Zpool_{stat}_{label}']:+.3f} "
                  f"min_z={out[f'{label}_min_z_{stat if stat=='E2' else 'lam'}']:+.3f} "
                  f"max_z={out[f'{label}_max_z_{stat if stat=='E2' else 'lam'}']:+.3f}")
    print(f"parseval_max_rel={out['parseval_max_rel_error']:.3e} "
          f"ok={out['ok']} verdict={out['verdict']}")
    print("ECDLP_RESULT_JSON: " + json.dumps(
        out, separators=(",", ":"), sort_keys=True))


if __name__ == "__main__":
    main()
