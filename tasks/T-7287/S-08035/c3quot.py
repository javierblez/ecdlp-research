import json, random, math, time
from math import isqrt

def is_prime(n):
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

def add(P,Q,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P;x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=3*x1*x1*pow(2*y1,-1,p)%p
    else:
        l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p
    return (x3,(l*(x1-x3)-y1)%p)

def neg(P,p): return None if P is None else (P[0],(-P[1])%p)

def mul(k,P,p):
    R=None
    while k:
        if k&1: R=add(R,P,p)
        P=add(P,P,p);k>>=1
    return R

def rand_point(b,p,rng):
    while True:
        x=rng.randrange(p);f=(x**3+b)%p
        if f and pow(f,(p-1)//2,p)==1: return (x,pow(f,(p+1)//4,p))

def bsgs_order(b,p,rng):
    w=isqrt(4*p)+2;lo=p+1-w;span=2*w;s=isqrt(span)+1
    cs=None
    for _ in range(8):
        P=rand_point(b,p,rng)
        baby={};R=None
        for j in range(s):
            baby.setdefault(R,[]).append(j);R=add(R,P,p)
        nsP=neg(mul(s,P,p),p);G=neg(mul(lo,P,p),p);out=set();i=0
        while i*s<=span:
            for j in baby.get(G,()):
                if i*s+j<=span: out.add(lo+i*s+j)
            G=add(G,nsP,p);i+=1
        cs=out if cs is None else cs&out
        if len(cs)==1:
            N=next(iter(cs))
            if mul(N,P,p) is None: return N
    return None

def f3(b,x1,x2,x3,p):
    return ((x1-x2)**2*x3*x3-2*((x1+x2)*x1*x2+2*b)*x3+(x1*x2)**2-4*b*(x1+x2))%p

def norm9(b,x1,x2,x3,w,p):
    r=1
    for a in range(3):
        for c in range(3):
            r=r*f3(b,x1,pow(w,a,p)*x2%p,pow(w,c,p)*x3%p,p)%p
    return r

def interp_coeffs(xs,ys,p):
    n=len(xs);coef=[0]*n
    for i in range(n):
        num=[1];den=1
        for j in range(n):
            if j==i: continue
            num=[( (num[k-1] if k>0 else 0)-xs[j]*(num[k] if k<len(num) else 0))%p for k in range(len(num)+1)]
            den=den*(xs[i]-xs[j])%p
        f=ys[i]*pow(den,-1,p)%p
        for k in range(n): coef[k]=(coef[k]+f*num[k])%p
    return coef

def degree_check(b,w,p,rng):
    inv_ok=True
    for _ in range(6):
        x=[rng.randrange(1,p) for _ in range(3)]
        base=norm9(b,x[0],x[1],x[2],w,p)
        for i in range(3):
            for j in range(3):
                for k in range(3):
                    if norm9(b,x[0]*pow(w,i,p)%p,x[1]*pow(w,j,p)%p,x[2]*pow(w,k,p)%p,w,p)!=base: inv_ok=False
    degs=[]
    for var in range(3):
        fixed=[rng.randrange(1,p) for _ in range(3)]
        ts=[];us=set()
        while len(ts)<24:
            t=rng.randrange(1,p);u=t**3%p
            if u in us: continue
            us.add(u);ts.append(t)
        us=[t**3%p for t in ts];ys=[]
        for t in ts:
            xx=list(fixed);xx[var]=t
            ys.append(norm9(b,xx[0],xx[1],xx[2],w,p))
        co=interp_coeffs(us,ys,p)
        d=max(i for i,c in enumerate(co) if c)
        degs.append(d)
    return inv_ok,degs

def f3_group_check(b,p,rng):
    ok=True
    for _ in range(40):
        P=rand_point(b,p,rng);Q=rand_point(b,p,rng)
        if P[0]==Q[0]: continue
        S=add(P,Q,p);D=add(P,neg(Q,p),p)
        ok=ok and f3(b,P[0],Q[0],S[0],p)==0 and f3(b,P[0],Q[0],D[0],p)==0
    return ok

def build_table(elems,p):
    tab={}
    n=len(elems)
    for i in range(n):
        Pi,ci,ii=elems[i]
        for j in range(i,n):
            Pj,cj,jj=elems[j]
            S=add(Pi,Pj,p)
            if S is None: continue
            if S not in tab: tab[S]=(ii,ci,jj,cj)
    return tab

def solve_state(ncol,r):
    return {'piv':{}, 'ncol':ncol}

def add_row(st,row,r):
    piv=st['piv']
    row=row[:]
    for c in range(len(row)-1):
        if row[c]%r==0: continue
        if c in piv:
            f=row[c]
            pr=piv[c]
            row=[(a-f*b2)%r for a,b2 in zip(row,pr)]
        else:
            inv=pow(row[c],-1,r)
            row=[a*inv%r for a in row]
            piv[c]=row
            return 'new'
    if row[-1]%r!=0: return 'inconsistent'
    return 'dep'

def back_solve(st,r):
    piv=st['piv'];n=st['ncol']
    sol=[None]*n
    for c in sorted(piv,reverse=True):
        row=piv[c]
        v=row[-1]
        for cc in range(c+1,n):
            if row[cc]: v=(v-row[cc]*sol[cc])%r
        sol[c]=v%r
    return sol

def run_curve(idx,p,b,r,w,lam,rng,M=32,NS=5000,CAP=120000):
    res=dict(idx=idx,p=p,r=r)
    inv_ok,degs=degree_check(b,w,p,rng)
    res['invariance_ok']=inv_ok;res['degrees_u123']=degs
    res['f3_group_law_ok']=f3_group_check(b,p,rng)
    P0=rand_point(b,p,rng)
    d=rng.randrange(2,r-1);Q=mul(d,P0,p)
    ords=[]
    seen=set();plain=[];orb=[]
    while len(orb)<M:
        a=rng.randrange(2,r-1);X=mul(a,P0,p)
        if X[0]**3%p in seen: continue
        seen.add(X[0]**3%p);orb.append((a,X))
    plain_seen=set();plain=[]
    while len(plain)<M:
        a=rng.randrange(2,r-1);X=mul(a,P0,p)
        if X[0] in plain_seen: continue
        plain_seen.add(X[0]);plain.append((a,X))
    E_orb=[];E_pl=[]
    for i,(a,X) in enumerate(orb):
        for k in range(3):
            Y=(pow(w,k,p)*X[0]%p,X[1]);c=pow(lam,k,r)
            E_orb.append((Y,c,i));E_orb.append((neg(Y,p),(-c)%r,i))
    for i,(a,X) in enumerate(plain):
        E_pl.append((X,1,i));E_pl.append((neg(X,p),r-1,i))
    for (Y,c,i) in E_orb:
        a=orb[i][0]
        assert mul(c*a%r,P0,p)==Y
    tab_o=build_table(E_orb,p);tab_p=build_table(E_pl,p)
    res['table_orbit']=len(tab_o);res['table_plain']=len(tab_p)
    res['exact_ratio']=len(tab_o)/len(tab_p)
    ho=hp=0
    st=solve_state(M+1,r);rels=0;samples=0;rank_full_at=None;bad=0
    while samples<CAP:
        u=rng.randrange(1,r);v=rng.randrange(1,r)
        R=add(mul(u,P0,p),mul(v,Q,p),p)
        samples+=1
        if R is None: continue
        inp=R in tab_p
        ino=R in tab_o
        if samples<=NS:
            hp+=inp;ho+=ino
        if ino and rank_full_at is None:
            i1,c1,i2,c2=tab_o[R]
            row=[0]*(M+2)
            row[0]=v
            row[1+i1]=(row[1+i1]-c1)%r
            row[1+i2]=(row[1+i2]-c2)%r
            row[-1]=(-u)%r
            s=add_row(st,row,r);rels+=1
            if s=='inconsistent': bad+=1
            if len(st['piv'])==M+1: rank_full_at=samples
        if samples>=NS and rank_full_at is not None: break
    res['hits_plain']=hp;res['hits_orbit']=ho
    res['relations_used']=rels;res['samples_to_full_rank']=rank_full_at;res['inconsistent_rows']=bad
    rec=False
    if rank_full_at is not None:
        sol=back_solve(st,r)
        rec=(sol[0]==d and all(sol[1+i]==orb[i][0]%r for i in range(M)))
    res['dl_recovered']=bool(rec)
    return res

def main():
    t0=time.time()
    rng=random.Random(72810)
    rows=[]
    while len(rows)<10:
        p=rng.randrange(1<<19,1<<20)|3
        if p%12!=7 or not is_prime(p): continue
        b=rng.randrange(1,p)
        r=bsgs_order(b,p,rng)
        if not r or not is_prime(r) or r==p or r%3!=1: continue
        g=2
        while pow(g,(p-1)//3,p)==1: g+=1
        w=pow(g,(p-1)//3,p)
        P=rand_point(b,p,rng)
        phiP=(w*P[0]%p,P[1])
        lam=None
        for l in range(2,r):
            if (l*l+l+1)%r==0: pass
            break
        g2=2
        while pow(g2,(r-1)//3,r)==1: g2+=1
        l1=pow(g2,(r-1)//3,r);l2=l1*l1%r
        for l in (l1,l2):
            if mul(l,P,p)==phiP: lam=l
        if lam is None: continue
        rows.append(run_curve(len(rows),p,b,r,w,lam,rng))
        rows[-1]['b']=b
    hp=sum(x['hits_plain'] for x in rows);ho=sum(x['hits_orbit'] for x in rows)
    ratio=ho/hp if hp else None
    se=ratio*math.sqrt(1/ho+1/hp) if hp and ho else None
    exact=sum(x['table_orbit'] for x in rows)/sum(x['table_plain'] for x in rows)
    deg_ok=all(x['invariance_ok'] and x['degrees_u123']==[6,6,6] for x in rows)
    rec=sum(x['dl_recovered'] for x in rows)
    if not deg_ok or ratio is None or ratio<6.0 or ratio>12.0: verdict='refutes'
    elif 7.65<=ratio<=10.35 and rec>=10: verdict='supports'
    else: verdict='inconclusive'
    out=dict(verdict=verdict,curves=len(rows),degree_all_6_and_invariant=bool(deg_ok),f3_group_law_ok=all(x['f3_group_law_ok'] for x in rows),
        pooled_hits_plain=hp,pooled_hits_orbit=ho,targets_per_curve=5000,pooled_ratio=ratio,ratio_se=se,exact_table_ratio=exact,
        dl_recovered=rec,samples_to_full_rank=[x['samples_to_full_rank'] for x in rows],inconsistent_rows=sum(x['inconsistent_rows'] for x in rows),
        per_curve=[{k:x[k] for k in ('idx','p','r','hits_plain','hits_orbit','exact_ratio','dl_recovered')} for x in rows],
        runtime_s=round(time.time()-t0,2),no_sub_sqrt_claim=True)
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
