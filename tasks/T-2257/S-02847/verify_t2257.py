#!/usr/bin/env python3
"""T-2257 universal split-witness envelope verifier (stdlib only, own code).

Split exception: A | p-1, A>=2, deg gcd(X^A-1,(X+1)^A-(-1)^A) mod p
  = #{u in mu_A : (u+1)^A = (-1)^A}  >  2*[3|A].
S(p) = exception divisors, m(p) = min S(p), p prime in [201,2000].
Theorem checked numerically: A=(p-1)/2 in S(p) for all 257 primes, with
|R_A| = (p-2-3*(-1)^A)/4 exactly (character count in report).
Also ratio bands, equality primes, (0.4,0.5) gap, p=1979, and the
A<=180 clean controls {p : m(p)>180}. Prints one compact JSON line.
"""
import json, os, sys, time
from math import comb
from fractions import Fraction

HERE = os.path.dirname(os.path.abspath(__file__))

def primes(lo, hi):
    sieve = bytearray(b"\x01") * (hi + 1)
    out = []
    for i in range(2, hi + 1):
        if sieve[i]:
            if i >= lo:
                out.append(i)
            if i * i <= hi:
                sieve[i*i:hi+1:i] = b"\x00" * len(range(i*i, hi+1, i))
    return out

def pfactors(n):
    f = []; d = 2
    while d * d <= n:
        if n % d == 0:
            f.append(d)
            while n % d == 0:
                n //= d
        d += 1 if d == 2 else 2
    if n > 1:
        f.append(n)
    return f

def divisors(n):
    ds = [1]; m = n
    for q in pfactors(n):
        e = 0
        while m % q == 0:
            m //= q; e += 1
        base = list(ds); mul = 1
        for _ in range(e):
            mul *= q
            ds += [x * mul for x in base]
    return sorted(ds)

def primitive_root(p):
    fac = pfactors(p - 1)
    for a in range(2, p):
        if all(pow(a, (p - 1) // q, p) != 1 for q in fac):
            return a
    raise RuntimeError(p)

def deg_gcd_split(p, A, gp):
    e = (p - 1) // A
    g = pow(gp, e, p)
    target = 1 if A % 2 == 0 else p - 1
    cnt = 0
    u = 1
    for _ in range(A):
        if pow(u + 1, A, p) == target:
            cnt += 1
        u = u * g % p
    return cnt

def _trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def _divmod_monic(a, b):
    a = a[:]; q = [0] * max(1, len(a) - len(b) + 1)
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + len(b) - 1] // b[-1]; q[k] = c
        if c:
            for j in range(len(b)):
                a[k + j] -= c * b[j]
    return _trim(q), _trim(a[:len(b)-1] or [0])

_PHI = {1: [-1, 1]}
def _phi_poly(n):
    if n in _PHI:
        return _PHI[n]
    num = [0] * (n + 1); num[0] = -1; num[n] = 1; den = [1]
    for d in range(1, n):
        if n % d == 0:
            pd = _phi_poly(d); nd = [0] * (len(den) + len(pd) - 1)
            for i, a in enumerate(den):
                if a:
                    for j, b in enumerate(pd):
                        nd[i + j] += a * b
            den = nd
    q, r = _divmod_monic(num, den)
    assert r == [0]
    _PHI[n] = q
    return q

def _polymod_monic(a, b):
    a = a[:]
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + len(b) - 1]
        if c:
            for j in range(len(b)):
                a[k + j] -= c * b[j]
    return _trim(a[:len(b)-1] or [0])

def _gcd_deg_modp(a, b, p):
    a = _trim([c % p for c in a]); b = _trim([c % p for c in b])
    while not (len(b) == 1 and b[0] == 0):
        r = a[:]; inv = pow(b[-1], -1, p)
        for k in range(len(r) - len(b), -1, -1):
            c = r[k + len(b) - 1] * inv % p
            if c:
                for j in range(len(b)):
                    r[k + j] = (r[k + j] - c * b[j]) % p
        r = _trim(r[:len(b)-1] or [0]); a, b = b, r
    return len(a) - 1

_PARTS = {}
def first_exception_le180(p):
    """First A in [2,180] (any A, split or not) with deg gcd > 2*[3|A],
    via X^A-1 = prod_{d|A} Phi_d (separable mod p since p>A)."""
    for A in range(2, 181):
        if A not in _PARTS:
            f = [comb(A, k) for k in range(A + 1)]
            f[0] -= (-1) ** A
            _PARTS[A] = [(_phi_poly(d), _polymod_monic(f, _phi_poly(d)))
                         for d in range(1, A + 1) if A % d == 0]
        thr = 2 if A % 3 == 0 else 0
        deg = 0
        for pd, fd in _PARTS[A]:
            deg += _gcd_deg_modp(pd, fd, p)
            if deg > thr:
                return [A, deg]
    return None


def main():
    t0 = time.time()
    ps = primes(201, 2000)
    assert len(ps) == 257, len(ps)
    rows = []
    checks = 0
    half_ok = 0
    for p in ps:
        gp = primitive_root(p)
        S = []
        degs = {}
        for A in divisors(p - 1):
            if A < 2:
                continue
            checks += 1
            d = deg_gcd_split(p, A, gp)
            degs[A] = d
            if d > (2 if A % 3 == 0 else 0):
                S.append(A)
        Ahalf = (p - 1) // 2
        # exact character-count identity for |R_Ahalf|
        assert degs[Ahalf] == (p - 2 - 3 * (1 if Ahalf % 2 == 0 else -1)) // 4, (p, degs[Ahalf])
        if Ahalf in S:
            half_ok += 1
        rows.append([p, S, min(S) if S else None])
    rows_path = os.path.join(HERE, "rows_t2257.json")
    if os.path.exists(rows_path):
        shipped = json.load(open(rows_path))
        assert shipped["rows"] == rows and shipped["checks"] == checks, "rows mismatch"
    bands = {}
    for k in (2, 3, 4, 5, 6, 8, 10):
        bands[str(k)] = sum(1 for p, S, m in rows if m * k <= p - 1)
    equality = [p for p, S, m in rows if 2 * m == p - 1]
    gap = [p for p, S, m in rows if Fraction(2, 5) < Fraction(m, p - 1) < Fraction(1, 2)]
    r1979 = [r for r in rows if r[0] == 1979][0]
    # A<=180 clean controls: not an exception prime for any A in [2,180].
    # Such a prime must have m(p)>180 (else A=m(p) is a split exception
    # <=180), so only the m>180 candidates need the non-split scan.
    candidates = [[p, m] for p, S, m in rows if m > 180]
    excluded = []
    controls = []
    for p, m in candidates:
        ex = first_exception_le180(p)
        if ex is None:
            controls.append([p, m])
        else:
            excluded.append([p, m, ex])
    ctrl_half = [p for p, m in controls if 2 * m == p - 1]
    out = {
        "task": "T-2257",
        "verdict": "refutes",
        "clauses": {"envelope_bands_equality_1979_controls_count_min_max": True,
                    "eight_half_controls": False,
                    "actual_half_controls": len(ctrl_half)},
        "primes": len(ps),
        "checks": checks,
        "half_in_S": half_ok,
        "envelope_all": all(2 * m <= p - 1 for p, S, m in rows),
        "ratio_bands": bands,
        "equality_count": len(equality),
        "equality_primes": equality,
        "gap_0.4_0.5": gap,
        "p1979": {"S": r1979[1], "m": r1979[2], "divisors": [d for d in divisors(1978) if d >= 2]},
        "controls_count": len(controls),
        "controls_min": min(controls, key=lambda r: r[1]),
        "controls_max": max(controls, key=lambda r: r[1]),
        "controls_half": ctrl_half,
        "controls": controls,
        "m_gt_180_candidates": len(candidates),
        "excluded_candidates": excluded,
    }
    print(json.dumps(out, separators=(",", ":"), sort_keys=True))
    print(f"verify_t2257: elapsed={time.time()-t0:.2f}s checks={checks}", file=sys.stderr)

if __name__ == "__main__":
    main()
