import json,time,collections
from cyclo2102 import *
A_LIST=[16,18,20,24,25,27,28,30,32,36,40,42,44,45,48,49,50,54,60,63,64,72,75,80,81]
def prime_divs(n):
    out=[];d=2
    while d*d<=n:
        if n%d==0:
            out.append(d)
            while n%d==0:n//=d
        d+=1
    if n>1:out.append(n)
    return out
cells=[]; counterexamples=[]; universal=[]
t0=time.time(); total_pairs=0
for A in A_LIST:
    phi=cyclotomic(A)
    # resultants once per (a,b), reuse across p
    res={}
    for a in range(A):
        for b in range(A):
            res[(a,b)]=resultant_phi(phi,trinomial(a,b))
    for p in prime_divs(A):
        hist=collections.Counter(); eq=gt=lt=common=zero=0; spot=[]
        for a in range(A):
            for b in range(A):
                total_pairs+=1
                r=res[(a,b)]
                deg=fp_gcd_deg(phi,trinomial(a,b),p)
                if r==0:
                    zero+=1; universal.append([A,p,a,b,deg]); continue
                v=vp(r,p)
                if deg>0:
                    common+=1; hist[v]+=1
                    if v==deg: eq+=1
                    elif v>deg: gt+=1; counterexamples.append([A,p,a,b,r,v,deg])
                    else: lt+=1; counterexamples.append([A,p,a,b,r,v,deg])
                else:
                    if v!=0: counterexamples.append([A,p,a,b,r,v,deg])
        cells.append(dict(A=A,p=p,pairs=A*A,zero=zero,common=common,eq=eq,gt=gt,lt=lt,hist={str(k):hist[k] for k in sorted(hist)}))
        print(A,p,"pairs",A*A,"zero",zero,"common",common,"eq",eq,"gt",gt,"lt",lt,"hist",dict(sorted(hist.items())),"elapsed",round(time.time()-t0),flush=True)
out=dict(cells=cells,counterexamples=counterexamples,universal=universal,total_cell_pairs=total_pairs,
         total_common=sum(c['common'] for c in cells),total_eq=sum(c['eq'] for c in cells),
         total_zero=sum(c['zero'] for c in cells))
json.dump(out,open("data2102.json","w"))
print("TOTAL",total_pairs,"common",out['total_common'],"eq",out['total_eq'],"zero",out['total_zero'],"counterexamples",len(counterexamples))
print("universal",universal)
print("elapsed",round(time.time()-t0))
