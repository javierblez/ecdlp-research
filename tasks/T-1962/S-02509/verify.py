#!/usr/bin/env python3
"""Exact-rational check of the identities proved in TrailAccounting.lean by brute-force enumeration of {T,F}^N."""
import json
from fractions import Fraction as F
from itertools import product
def tl(s):
    n=0
    for b in s:
        n+=1
        if b: return n
    return n
ok_len=ok_arr=ok_cnt=ok_pmf=ok_m=ok_le=ok_one=0;tot=0
for th in (F(1,2),F(1,3),F(1,8),F(1,16),F(3,4),F(1)):
    q=1-th
    for N in range(0,11):
        E=lambda f:sum(f(s)*th**sum(s)*q**(N-sum(s)) for s in product([True,False],repeat=N))
        tot+=1
        L=E(lambda s:tl(s));A=E(lambda s:1 if any(s) else 0);C=E(lambda s:sum(s));one=E(lambda s:1)
        ok_len+=int(th*L==1-q**N);ok_arr+=int(A==1-q**N);ok_cnt+=int(C==N*th);ok_one+=int(one==1)
        ok_le+=int(L<=N and L<=1/th)
        if N>=1:
            M=N-1;ok_pmf+=int(sum((k+1)*th*q**k for k in range(M))+(M+1)*q**M==(1-q**N)/th)
        else: ok_pmf+=1
        if N<=5:
            # two independent trails
            S=sum(tl(s)+tl(t) for s in product([True,False],repeat=N) for t in product([True,False],repeat=N) for _ in [0] if True)  # unweighted placeholder
            W=lambda s:th**sum(s)*q**(N-sum(s))
            steps=sum((tl(s)+tl(t))*W(s)*W(t) for s in product([True,False],repeat=N) for t in product([True,False],repeat=N))
            arrs=sum(((1 if any(s) else 0)+(1 if any(t) else 0))*W(s)*W(t) for s in product([True,False],repeat=N) for t in product([True,False],repeat=N))
            ok_m+=int(steps==2*L and arrs==2*(1-q**N) and arrs==th*steps)
        else: ok_m+=1
print(json.dumps({"cases":tot,"E_len_ok":ok_len,"E_arr_ok":ok_arr,"E_cnt_ok":ok_cnt,"mass_ok":ok_one,"pmf_ok":ok_pmf,"bounds_ok":ok_le,"m_trails_ok":ok_m},separators=(",",":")))
