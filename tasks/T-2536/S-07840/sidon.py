import random, math, cmath, json, statistics, time
t0=time.time()
rng=random.Random(2536)
def isprime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1;s=0
    while d%2==0: d//=2;s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True
def rand_prime(bits):
    while True:
        p=rng.getrandbits(bits)|(1<<(bits-1))|1
        if isprime(p): return p
def is_sidon(S,r):
    if len(set(S))!=len(S): return False
    D=set()
    for i in S:
        for j in S:
            if i!=j:
                d=(i-j)%r
                if d in D: return False
                D.add(d)
    return True
def greedy_sidon(r,m,tries):
    if m*(m-1)>r-1: return None
    for _ in range(tries):
        S=[];D=set();order=list(range(r));rng.shuffle(order)
        for x in order:
            seen=set();ok=True
            for a in S:
                d1=(x-a)%r;d2=(a-x)%r
                if d1==d2 or d1 in D or d2 in D or d1 in seen or d2 in seen: ok=False;break
                seen.add(d1);seen.add(d2)
            if ok:
                S.append(x);D|=seen
                if len(S)==m: return sorted(S)
    return None
def lam(S,r):
    m=len(S);h=(r-1)//2
    step=[cmath.exp(2j*math.pi*a/r) for a in S]
    z=[1+0j]*m;md=0.0;mu=0.0
    for k in range(1,h+1):
        z=[x*y for x,y in zip(z,step)]
        s=sum(z)
        v=abs(s)
        if v>md: md=v
        w=abs(s.real)
        if w>mu: mu=w
    return md/m,mu/m
def wilson(k,n,zc=1.96):
    ph=k/n;d=1+zc*zc/n
    c=(ph+zc*zc/(2*n))/d;h=zc*math.sqrt(ph*(1-ph)/n+zc*zc/(4*n*n))/d
    return c-h,c+h
cells=[]
for bits in (10,12,14):
    ps=set()
    while len(ps)<8: ps.add(rand_prime(bits))
    for r in sorted(ps):
        for m in (8,16,32):
            S=greedy_sidon(r,m,300)
            cell={"r":r,"bits":bits,"m":m,"sidon":S is not None}
            if S is not None:
                assert is_sidon(S,r)
                d,u=lam(S,r)
                rd=[];ru=[]
                for _ in range(100):
                    R=rng.sample(range(r),m)
                    a,b=lam(R,r);rd.append(1-a);ru.append(1-b)
                md=statistics.median(rd);mu=statistics.median(ru)
                cell.update({"gap_dir":round(1-d,5),"gap_und":round(1-u,5),"med_dir":round(md,5),"med_und":round(mu,5),"ratio_dir":round((1-d)/md,4),"ratio_und":round((1-u)/mu,4)})
            cells.append(cell)
con=[c for c in cells if c["sidon"]]
def summarize(key):
    rat=[c[key] for c in con]
    win=sum(1 for x in rat if x>1.0);s10=sum(1 for x in rat if x>=1.10)
    lo,hi=wilson(s10,len(rat))
    return {"cells":len(rat),"median_ratio":round(statistics.median(rat),4),"beats_median":win,"ge_10pct":s10,"frac_ge_10pct":round(s10/len(rat),4),"wilson95":[round(lo,4),round(hi,4)],"frac_ge_10pct_of_all_72":round(s10/72,4)}
out={"cells_total":len(cells),"cells_with_sidon":len(con),"no_sidon_by_counting":sum(1 for c in cells if c["m"]*(c["m"]-1)>c["r"]-1),"directed":summarize("ratio_dir"),"undirected":summarize("ratio_und")}
D=out["directed"]
if D["median_ratio"]<=1.03 or D["beats_median"]/D["cells"]<0.55: v="refutes"
elif D["frac_ge_10pct"]>=0.75 and D["wilson95"][0]>0.60: v="supports"
else: v="inconclusive"
out["verdict"]=v
bym={}
for c in con: bym.setdefault(c["m"],[]).append(c["ratio_dir"])
out["median_ratio_dir_by_m"]={str(m):round(statistics.median(x),4) for m,x in sorted(bym.items())}
out["no_sub_sqrt_claim"]=True
out["runtime_s"]=round(time.time()-t0,1)
print("ECDLP_RESULT_JSON: "+json.dumps(out))
