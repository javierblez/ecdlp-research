import random, itertools, json
def monos(n,d):
    return [m for m in itertools.product(range(d+1),repeat=n) if sum(m)<=d]
def pmul(f,g,p):
    r={}
    for a,c in f.items():
        for b,e in g.items():
            k=tuple(x+y for x,y in zip(a,b)); r[k]=(r.get(k,0)+c*e)%p
    return {k:v for k,v in r.items() if v}
def padd(f,g,p,s=1):
    r=dict(f)
    for k,v in g.items(): r[k]=(r.get(k,0)+s*v)%p
    return {k:v for k,v in r.items() if v}
def const(c,p): return {(0,0):c%p} if c%p else {}
def sc(f,c,p): return {k:v*c%p for k,v in f.items() if v*c%p}
X1={(1,0):1}; X2={(0,1):1}
def s3(a,b,xr,p):
    A=padd(X1,X2,p,-1); t1=pmul(pmul(A,A,p),const(xr*xr,p),p)
    s=padd(X1,X2,p); x12=pmul(X1,X2,p)
    m=pmul(s,padd(x12,const(a,p),p),p); m=padd(m,const(2*b,p),p)
    t2=sc(m,-2*xr,p)
    u=padd(x12,const(-a,p),p); t3=padd(pmul(u,u,p),sc(s,4*b,p),p,-1)
    return padd(padd(t1,t2,p),t3,p)
def fb(B,p):
    r={(0,0):1}
    for f in range(B): r=pmul(r,padd(X1,const(f,p),p,-1),p)
    return r
def rank(rows,p):
    piv={};r=0
    for row in rows:
        row=dict(row)
        while row:
            c=min(row)
            if c in piv:
                f=row[c]; pr=piv[c]
                for k,v in pr.items():
                    nv=(row.get(k,0)-f*v)%p
                    if nv: row[k]=nv
                    else: row.pop(k,None)
            else:
                inv=pow(row[c],-1,p); piv[c]={k:v*inv%p for k,v in row.items()}; r+=1; break
    return r
def macaulay(gens,d,p):
    rows=[]
    for g in gens:
        dg=max(sum(k) for k in g)
        for m in monos(2,d-dg): rows.append(pmul(g,{m:1},p))
    return rank(rows,p)
def froberg(degs,n,N=8):
    s=[1]+[0]*N
    for d in degs:
        t=s[:]
        for i in range(N+1-d): t[i+d]-=s[i]
        s=t
    for _ in range(n):
        for i in range(1,N+1): s[i]+=s[i-1]
    out=[]
    for c in s:
        if c<=0: break
        out.append(c)
    return out
def rand_poly(deg,p):
    return {m:random.randrange(p) for m in monos(2,deg)}
random.seed(1)
res=[];ok=True
for p in [10007,10009,32003]:
  for B in [2,3]:
    for trial in range(3):
        while True:
            a,b=random.randrange(p),random.randrange(p)
            if (4*a**3+27*b*b)%p: break
        xs=random.sample(range(p),2)
        g=[s3(a,b,x,p) for x in xs]+[fb(B,p)]
        degs=[max(sum(k) for k in f) for f in g]
        ctrl=[rand_poly(d,p) for d in degs]
        obs=[macaulay(g,d,p) for d in range(2,7)]
        con=[macaulay(ctrl,d,p) for d in range(2,7)]
        hf=froberg(degs,2)
        pred=[len(monos(2,d))-sum(hf[:d+1]) if False else None for d in range(2,7)]
        res.append(dict(p=p,B=B,degs=degs,obs=obs,ctrl=con,froberg=hf,match=obs==con))
        ok&=obs==con
print("ECDLP_RESULT_JSON:",json.dumps({"ok":ok,"cases":len(res),"sample":res[0],"mismatches":[r for r in res if not r["match"]]}))
