#!/usr/bin/env python3
"""T-2230 verifier (stdlib only, own code).

Root-GCD criterion: cell (A,p) is an exception iff
  deg gcd(X^A-1, (X+1)^A-(-1)^A) mod p  >  2*[3|A].

Part 1: recover A<=120 exception primes p in [201,2000] (A=2..120).
  deg gcd = sum_{d|A} deg gcd(Phi_d, (X+1)^A-(-1)^A) mod p
  (X^A-1 = prod Phi_d, separable mod p since p>A, factors coprime mod p).
Part 2: controls = 91 primes in [201,2000] that are NOT A<=120 exception
  primes; scan every divisor A>=2 of p-1 (663 checks). Split cell:
  deg gcd = #{u in mu_A : (u+1)^A = (-1)^A}; close3 cross-check.
  Also direct divisor checks for 757/1009/1321 five-element antichains,
  and numeric R_A subset R_B / cube-root checks behind the proof.
Part 3: S(p), M(p), upward closure, histogram, min range, examples.
  Compares shipped rows_t2230.json when present. Prints compact JSON.
"""
import json, os, sys
from math import comb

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

def trim(a):
    while len(a) > 1 and a[-1] == 0:
        a.pop()
    return a

def poly_divmod_monic(a, b):
    a = a[:]
    q = [0] * max(1, len(a) - len(b) + 1)
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + len(b) - 1] // b[-1]
        q[k] = c
        if c:
            for j in range(len(b)):
                a[k + j] -= c * b[j]
    return trim(q), trim(a[:len(b)-1] or [0])

PHI = {1: [-1, 1]}
def phi_poly(n):
    if n in PHI:
        return PHI[n]
    num = [0] * (n + 1); num[0] = -1; num[n] = 1
    den = [1]
    for d in range(1, n):
        if n % d == 0:
            pd = phi_poly(d)
            nd = [0] * (len(den) + len(pd) - 1)
            for i, a in enumerate(den):
                if a:
                    for j, b in enumerate(pd):
                        nd[i + j] += a * b
            den = nd
    q, r = poly_divmod_monic(num, den)
    assert r == [0], (n, r)
    PHI[n] = q
    return q

def polymod_monic(a, b):
    a = a[:]
    for k in range(len(a) - len(b), -1, -1):
        c = a[k + len(b) - 1]
        if c:
            for j in range(len(b)):
                a[k + j] -= c * b[j]
    return trim(a[:len(b)-1] or [0])

def gcd_deg_modp(a, b, p):
    a = trim([c % p for c in a]); b = trim([c % p for c in b])
    while not (len(b) == 1 and b[0] == 0):
        r = a[:]
        inv = pow(b[-1], -1, p)
        for k in range(len(r) - len(b), -1, -1):
            c = r[k + len(b) - 1] * inv % p
            if c:
                for j in range(len(b)):
                    r[k + j] = (r[k + j] - c * b[j]) % p
        r = trim(r[:len(b)-1] or [0])
        a, b = b, r
    return len(a) - 1

def exception_primes_120(ps):
    exc_cells = 0
    exc_primes = set()
    per_A = {}
    for A in range(2, 121):
        f = [comb(A, k) for k in range(A + 1)]
        f[0] -= (-1) ** A
        parts = []
        for d in range(1, A + 1):
            if A % d == 0:
                pd = phi_poly(d)
                parts.append((pd, polymod_monic(f, pd)))
        thr = 2 if A % 3 == 0 else 0
        lst = []
        for p in ps:
            deg = sum(gcd_deg_modp(pd, fd, p) for pd, fd in parts)
            if deg > thr:
                lst.append(p); exc_cells += 1; exc_primes.add(p)
        per_A[A] = lst
    return sorted(exc_primes), exc_cells, per_A

def divisors_ge2(n):
    ds = [d for d in range(2, n + 1) if n % d == 0]
    return ds

def split_cell(A, p):
    """Return (deg_gcd, close3) for split cell A | p-1."""
    mu = [u for u in range(1, p) if pow(u, A, p) == 1]
    assert len(mu) == A, (A, p, len(mu))
    target = (-1) ** A % p
    deg = sum(1 for u in mu if pow(u + 1, A, p) == target)
    close3 = 0
    for u in mu:
        if u == p - 1:
            continue
        u2 = (-pow(u + 1, -1, p)) % p
        if pow(u2, A, p) == 1:
            close3 += 1
    return deg, close3


def scan_prime(p):
    """Return (S, M, checks, close3_mismatch, deg_by_A)."""
    S=[]; checks=0; mismatch=0; deg_by_A={}
    for A in divisors_ge2(p-1):
        checks+=1
        deg,close3=split_cell(A,p)
        deg_by_A[A]=deg
        thr=2 if A%3==0 else 0
        if (deg>thr)!=(close3>thr): mismatch+=1
        if deg>thr: S.append(A)
    M=[a for a in S if not any(b<a and a%b==0 for b in S)]
    return S,M,checks,mismatch,deg_by_A

def main():
    ps=primes(201,2000)
    assert len(ps)==257
    exc_primes,exc_cells,per_A=exception_primes_120(ps)
    controls=[p for p in ps if p not in set(exc_primes)]

    rows=[]; checks=0; mismatch=0; total_S=0
    upward_fail=[]; filter_fail=[]; pminus1_fail=[]; empty=[]
    hist={}; three=[]; max_S=(0,None); min_range=[]
    # numeric proof checks: R_A subset R_B via deg monotonicity is not
    # enough; recompute root sets for divisor pairs on control primes.
    root_subset_fail=0; cube_case_pairs=0; cube_case_fail=0
    for p in controls:
        S,M,c,mm,deg_by_A=scan_prime(p)
        checks+=c; mismatch+=mm; total_S+=len(S)
        rows.append([p,S,M])
        if not S: empty.append(p)
        if p-1 not in S: pminus1_fail.append(p)
        divs=divisors_ge2(p-1)
        for a in S:
            for b in divs:
                if b%a==0 and b not in S: upward_fail.append([p,a,b])
        if sorted({b for m in M for b in S if b%m==0})!=S: filter_fail.append(p)
        hist[len(M)]=hist.get(len(M),0)+1
        if len(M)==3: three.append(p)
        if len(S)>max_S[0]: max_S=(len(S),p)
        if S: min_range.append((min(S),p))
        # root-set containment spot verification for all divisor pairs
        R={}
        for A in divs:
            target=(-1)**A%p
            R[A]={u for u in range(1,p) if pow(u,A,p)==1 and pow(u+1,A,p)==target}
            assert len(R[A])==deg_by_A[A]
        for A in divs:
            for B in divs:
                if B%A==0 and B>A:
                    if not R[A]<=R[B]: root_subset_fail+=1
                    if B%3==0 and A%3!=0:
                        cube_case_pairs+=1
                        # two primitive cube roots in R_B, not in R_A
                        cubes=[u for u in R[B] if u!=1 and pow(u,3,p)==1]
                        if len(cubes)!=2 or any(u in R[A] for u in cubes):
                            cube_case_fail+=1
    by_p={r[0]:r for r in rows}
    five={}
    five_checks=0; five_mismatch=0
    for p in (757,1009,1321):
        S,M,c,mm,_=scan_prime(p)
        five_checks+=c; five_mismatch+=mm
        five[str(p)]={"S":S,"M":M}
    min_lo=min(min_range); min_hi=max(min_range)
    result={
        "task":"T-2230","ok":True,
        "primes_201_2000":len(ps),
        "exception_primes_A_le_120":len(exc_primes),
        "exception_cells_A_le_120":exc_cells,
        "control_primes":len(controls),
        "divisor_checks":checks,
        "total_S":total_S,
        "close3_criterion_mismatches":mismatch,
        "empty_S":empty,
        "p_minus_1_failures":pminus1_fail,
        "upward_closure_failures":len(upward_fail),
        "filter_decomposition_failures":len(filter_fail),
        "root_subset_failures":root_subset_fail,
        "cube_case_pairs_checked":cube_case_pairs,
        "cube_case_failures":cube_case_fail,
        "min_S_min":min_lo[0],"min_S_min_prime":min_lo[1],
        "min_S_max":min_hi[0],"min_S_max_prime":min_hi[1],
        "all_min_gt_120":all(m>120 for m,_ in min_range),
        "M_size_hist":{str(k):hist[k] for k in sorted(hist)},
        "total_minimal":sum(len(r[2]) for r in rows),
        "three_element_primes":three,
        "max_S_size":max_S[0],"max_S_prime":max_S[1],
        "case_1621":{"S":by_p[1621][1],"M":by_p[1621][2]},
        "case_1783":{"S":by_p[1783][1],"M":by_p[1783][2]},
        "case_347":{"S":by_p[347][1],"M":by_p[347][2]},
        "case_509":{"S":by_p[509][1],"M":by_p[509][2]},
        "case_733":{"S":by_p[733][1],"M":by_p[733][2]},
        "five_element_checks":five,
        "five_element_divisor_checks":five_checks,
        "H_supported":(
            len(exc_primes)==166 and len(controls)==91 and checks==663
            and not empty and not pminus1_fail and not upward_fail
            and not filter_fail and root_subset_fail==0 and cube_case_fail==0
            and min_lo==(121,727) and min_hi==(989,1979)
            and all(m>120 for m,_ in min_range)
            and hist=={1:74,2:15,3:2} and three==[1621,1783]
            and max_S==(9,1621)
            and by_p[1621][1]==[135,162,180,270,324,405,540,810,1620]
            and by_p[1621][2]==[135,162,180]
            and by_p[1783][1]==[162,198,297,594,891,1782]
            and by_p[1783][2]==[162,198,297]
            and by_p[347][1]==[173,346] and by_p[347][2]==[173]
            and by_p[509][1]==[127,254,508] and by_p[509][2]==[127]
            and by_p[733][1]==[122,183,244,366,732] and by_p[733][2]==[122,183]
            and five["757"]["M"]==[36,54,84,126,189]
            and five["1009"]["M"]==[48,72,112,126,168]
            and five["1321"]["M"]==[60,88,110,132,165]
        ),
    }
    rows_path=None
    for cand in ("rows_t2230.json",
                 os.path.join(os.path.dirname(os.path.abspath(__file__)),
                              "rows_t2230.json")):
        if os.path.exists(cand):
            rows_path=cand; break
    if rows_path:
        shipped=json.load(open(rows_path))
        result["shipped_rows_match"]=(shipped.get("rows")==rows)
        result["ok"]=result["ok"] and result["shipped_rows_match"]
    if "--write-rows" in sys.argv:
        with open("rows_t2230.json","w") as fh:
            json.dump({"task":"T-2230","columns":["p","S(p)","M(p)"],
                       "rows":rows},fh,separators=(",",":"))
    result["ok"]=result["ok"] and result["H_supported"]
    print(json.dumps(result,separators=(",",":"),sort_keys=True))
    return 0 if result["ok"] else 1

if __name__=="__main__":
    sys.exit(main())
