import math, random, json, time
from math import isqrt, sqrt

def is_prime(n):
    if n<2: return False
    for q in (2,3,5,7,11,13,17,19,23,29,31,37):
        if n%q==0: return n==q
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in (2,3,5,7,11,13,17,19,23,29,31,37):
        x=pow(a,d,n)
        if x in (1,n-1): continue
        for _ in range(s-1):
            x=x*x%n
            if x==n-1: break
        else: return False
    return True

def add(P,Q,a,p):
    if P is None: return Q
    if Q is None: return P
    x1,y1=P; x2,y2=Q
    if x1==x2:
        if (y1+y2)%p==0: return None
        l=(3*x1*x1+a)*pow(2*y1,-1,p)%p
    else:
        l=(y2-y1)*pow(x2-x1,-1,p)%p
    x3=(l*l-x1-x2)%p
    return (x3,(l*(x1-x3)-y1)%p)

def neg(P,p): return None if P is None else (P[0],(-P[1])%p)

def mul(k,P,a,p):
    R=None
    while k:
        if k&1: R=add(R,P,a,p)
        P=add(P,P,a,p); k>>=1
    return R

def sqrt_mod(n,p):
    n%=p
    if n==0: return 0
    if pow(n,(p-1)//2,p)!=1: return None
    if p%4==3: return pow(n,(p+1)//4,p)
    q=p-1; s=0
    while q%2==0: q//=2; s+=1
    z=2
    while pow(z,(p-1)//2,p)!=p-1: z+=1
    m,c,t,r=s,pow(z,q,p),pow(n,q,p),pow(n,(q+1)//2,p)
    while t!=1:
        i=0; tt=t
        while tt!=1: tt=tt*tt%p; i+=1
        b=pow(c,1<<(m-i-1),p); m=i; c=b*b%p; t=t*c%p; r=r*b%p
    return r

def rand_point(a,b,p,rng):
    while True:
        x=rng.randrange(p); y=sqrt_mod(x**3+a*x+b,p)
        if y is not None and y!=0: return (x,y)

def candidates(P,a,p):
    w=isqrt(4*p)//2+2
    lo=p+1-w; span=2*w
    s=isqrt(span)+1
    baby={}; R=None; dup=False
    for j in range(s):
        if R in baby: dup=True
        baby.setdefault(R,[]).append(j); R=add(R,P,a,p)
    sP=mul(s,P,a,p); nsP=neg(sP,p)
    target=neg(mul(lo,P,a,p),p); out=set(); G=target; i=0
    while i*s<=span:
        for j in baby.get(G,()):
            m=i*s+j
            if m<=span: out.add(lo+m)
        G=add(G,nsP,a,p); i+=1
    return out,dup

def order(rng,a,b,p):
    P1=rand_point(a,b,p,rng); P2=rand_point(a,b,p,rng)
    c1,d1=candidates(P1,a,p); c2,d2=candidates(P2,a,p)
    inter=c1&c2
    if len(inter)!=1: return None
    N=next(iter(inter))
    if not is_prime(N) or N==p: return None
    if mul(N,P1,a,p) is not None or mul(N,P2,a,p) is not None: return None
    return N

def factor(n):
    f={}; d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1; n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f

def gen(seed,kind,need):
    rng=random.Random(seed*10+(1 if kind=="j0" else 0)); out=[]; tried=0
    while len(out)<need:
        p=rng.randrange(1<<19,1<<24)|1
        if p<(1<<19) or not is_prime(p): continue
        if kind=="j0":
            if p%3!=1: continue
            a,b=0,rng.randrange(1,p)
        else:
            a,b=rng.randrange(1,p),rng.randrange(1,p)
            if (4*a**3+27*b*b)%p==0: continue
        tried+=1
        r=order(rng,a,b,p)
        if r is None: continue
        if kind=="j0": assert r%6==1
        out.append((p,a,b,r))
    return out,tried


import random as _r

def gen_j0(seed):
    rng=_r.Random(seed); out=[]
    for bits,need in ((16,6),(18,6)):
        got=0
        while got<need:
            p=rng.randrange(1<<(bits-1),1<<bits)|1
            if not is_prime(p) or p%3!=1: continue
            b=rng.randrange(1,p)
            r=order(rng,0,b,p)
            if r is None or r%6!=1: continue
            while True:
                c=rng.randrange(2,p); beta=pow(c,(p-1)//3,p)
                if beta!=1: break
            P=rand_point(0,b,p,rng)
            lam=None
            while lam is None:
                c=rng.randrange(2,r); l0=pow(c,(r-1)//3,r)
                if l0==1: continue
                for l in (l0,l0*l0%r):
                    Q=mul(l,P,0,p)
                    if Q==(beta*P[0]%p,P[1]): lam=l
            assert pow(beta,3,p)==1 and beta!=1 and (lam*lam+lam+1)%r==0
            out.append(dict(bits=bits,p=p,b=b,r=r,beta=beta,lam=lam,P=P)); got+=1
    return out

def run_curve(cv,J,mode,M,T,rng):
    p,r,beta,lam,P=cv['p'],cv['r'],cv['beta'],cv['lam'],cv['P']
    bp=[1,beta,beta*beta%p]; lp=[1,lam,lam*lam%r]
    sc=[rng.randrange(1,r) for _ in range(J)]
    S=[mul(k,P,0,p) for k in sc]
    def canon(N):
        x,y=N; best=None
        yy=y if y<=p-y else p-y; sg=1 if y<=p-y else -1
        for k in range(3):
            xk=bp[k]*x%p
            key=(xk,yy)
            if best is None or key<best[0]: best=(key,k)
        (xk,yy),k=best
        return (xk,yy),(sg*lp[k])%r
    st=dict(chains=0,perm=0,trans=0,steps=0,late=0,cens=0,inv_fail=0,orbits=0,term=0,len=0)
    for _ in range(M):
        a=rng.randrange(1,r); R0=mul(a,P,0,p)
        R,m=canon(R0); a=a*m%r; seq=[R]; A=[a]
        for t in range(T):
            x=R[0]
            h=(x&0xffffffff)%J if mode=="stat" else((x^((t*0x9e3779b9)&0xffffffff))&0xffffffff)%J
            N=add(R,S[h],0,p); a=(a+sc[h])%r
            if N is None: st['term']+=1; R=None; break
            R,m=canon(N); a=a*m%r; seq.append(R)
        okinv=(mul(a,P,0,p)==R)
        if not okinv: st['inv_fail']+=1
        n=len(seq); st['chains']+=1; st['steps']+=n-1; st['orbits']+=len(set(seq)); st['len']+=n
        perm=False
        for t in range(n-1):
            d=0
            for dd in range(1,13):
                if t+dd<n and seq[t+dd]==seq[t]: d=dd; break
            if not d: continue
            if t+d+2>n-1: st['cens']+=1; continue
            if all(seq[q+d]==seq[q] for q in range(t,n-d)): perm=True; break
            if any(seq[t+d+k]!=seq[t+k] for k in (1,2)): st['trans']+=1
            else: st['late']+=1
        st['perm']+=perm
    return st

def main():
    t0=time.time(); cvs=gen_j0(87201); rng=_r.Random(87201)
    Js=[8,16,64,256]; M=150; T=80; by={}
    for mode in ("stat","rain"):
        for J in Js:
            agg=dict(chains=0,perm=0,trans=0,steps=0,late=0,cens=0,inv_fail=0,orbits=0,term=0,len=0)
            for cv in cvs:
                st=run_curve(cv,J,mode,M,T,rng)
                for k in agg: agg[k]+=st[k]
            by.setdefault(mode,{})[J]=dict(perm_trap_rate=round(agg['perm']/agg['chains'],4),
              transient_per_step=round(agg['trans']/agg['steps'],5),transient_x_J=round(agg['trans']/agg['steps']*J,4),
              late_escape_events=agg['late'],censored_events=agg['cens'],
              distinct_orbits_per_chain=round(agg['orbits']/agg['chains'],2),mean_len=round(agg['len']/agg['chains'],2),
              terminated=agg['term'],inv_fail=agg['inv_fail'],chains=agg['chains'])
    inv=sum(by[m][J]['inv_fail'] for m in by for J in Js)
    tr=[by['rain'][J]['transient_per_step'] for J in Js]
    mono=all(tr[i]>=tr[i+1] for i in range(3))
    import math as m_
    slope=(m_.log(tr[-1])-m_.log(tr[0]))/(m_.log(Js[-1])-m_.log(Js[0])) if min(tr)>0 else None
    out=dict(ok=True,curves=len(cvs),by_J=by,invariant_failures=inv,
      chains_total=sum(by[m][J]['chains'] for m in by for J in Js),
      rain_perm_le_1pct=all(by['rain'][J]['perm_trap_rate']<=0.01 for J in Js),
      stat_perm_rates=[by['stat'][J]['perm_trap_rate'] for J in Js],
      rain_transient_monotone=mono,rain_loglog_slope=None if slope is None else round(slope,3),
      no_sub_sqrt_claim=True,secs=round(time.time()-t0,1))
    print("ECDLP_RESULT_JSON:",json.dumps(out))
main()
