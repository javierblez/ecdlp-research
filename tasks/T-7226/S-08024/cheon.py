import json, math, random
from math import isqrt, comb

CNT={'add':0,'smul':0}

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

def factor(n):
    f={};d=2
    while d*d<=n:
        while n%d==0: f[d]=f.get(d,0)+1;n//=d
        d+=1 if d==2 else 2
    if n>1: f[n]=f.get(n,0)+1
    return f

class Curve:
    def __init__(self,a,b,p):
        self.a=a;self.b=b;self.p=p
    def add(self,P,Q):
        if P is None: return Q
        if Q is None: return P
        p=self.p
        x1,y1=P;x2,y2=Q
        if x1==x2:
            if (y1+y2)%p==0: return None
            l=(3*x1*x1+self.a)*pow(2*y1,-1,p)%p
        else:
            l=(y2-y1)*pow(x2-x1,-1,p)%p
        CNT['add']+=1
        x3=(l*l-x1-x2)%p
        return (x3,(l*(x1-x3)-y1)%p)
    def neg(self,P):
        return None if P is None else (P[0],(-P[1])%self.p)
    def smul(self,k,P):
        CNT['smul']+=1
        R=None
        if k<0: k=-k;P=self.neg(P)
        while k:
            if k&1: R=self.add(R,P)
            k>>=1
            if k: P=self.add(P,P)
        return R
    def rand_point(self,rng):
        p=self.p
        while True:
            x=rng.randrange(p);f=(x**3+self.a*x+self.b)%p
            if f and pow(f,(p-1)//2,p)==1: return (x,pow(f,(p+1)//4,p))

def curve_order(E,rng):
    p=E.p
    w=isqrt(4*p)+2;lo=p+1-w;span=2*w;s=isqrt(span)+1
    cs=None
    for _ in range(8):
        P=E.rand_point(rng)
        baby={};R=None
        for j in range(s):
            baby.setdefault(R,[]).append(j);R=E.add(R,P)
        nsP=E.neg(E.smul(s,P));lP=E.smul(lo,P);G=E.neg(lP);out=set();i=0
        while i*s<=span:
            for j in baby.get(G,()):
                if i*s+j<=span: out.add(lo+i*s+j)
            G=E.add(G,nsP);i+=1
        cs=out if cs is None else cs&out
        if len(cs)==1:
            N=next(iter(cs))
            if E.smul(N,P) is None: return N
    return None

def best_divisor(m,target,lo=32,hi=800):
    best=None
    for d in range(lo,hi+1):
        if m%d==0:
            if best is None or abs(math.log(d/target))<abs(math.log(best/target)): best=d
    return best

def gen_curves(seed):
    rng=random.Random(seed)
    out=[]
    for bits in (22,25,28):
        need={'plus':4,'minus':4}
        got=[]
        while need['plus'] or need['minus']:
            p=rng.randrange(1<<(bits-1),1<<bits)|3
            if p%4!=3 or not is_prime(p): continue
            a=rng.randrange(1,p);b=rng.randrange(p)
            if (4*a**3+27*b*b)%p==0: continue
            E=Curve(a,b,p)
            r=curve_order(E,rng)
            if not r or not is_prime(r) or r<(1<<(bits-2)): continue
            P=E.rand_point(rng)
            if E.smul(r,P) is not None: continue
            t=r**(1/3)
            for kind,m in (('plus',r+1),('minus',r-1)):
                if need[kind]:
                    d=best_divisor(m,t)
                    if d and 0.5<=d/t<=2.0:
                        need[kind]-=1
                        got.append(dict(bits=bits,kind=kind,E=E,r=r,P=P,d=d))
                        break
        out+=got
    return out,rng

def nonresidue(r):
    d=2
    while pow(d,(r-1)//2,r)!=r-1: d+=1
    return d

class Norm1:
    def __init__(self,r,delta):
        self.r=r;self.delta=delta
    def mul(self,u,v):
        r=self.r
        return ((u[0]*v[0]+self.delta*u[1]*v[1])%r,(u[0]*v[1]+u[1]*v[0])%r)
    def pow(self,u,e):
        res=(1,0)
        if e<0: u=self.inv(u);e=-e
        while e:
            if e&1: res=self.mul(res,u)
            u=self.mul(u,u);e>>=1
        return res
    def inv(self,u):
        return (u[0],(-u[1])%self.r)
    def psi(self,n):
        r=self.r
        den=pow((n*n-self.delta)%r,-1,r)
        return (((n*n+self.delta)*den)%r,(2*n*den)%r)
    def psi_inv(self,c):
        r=self.r
        x,y=c
        return (y*self.delta*pow((x-1)%r,-1,r))%r

def cheon_plus(E,r,P,Q,n,d,rng,inst):
    CNT['add']=0;CNT['smul']=0
    delta=nonresidue(r)
    G=Norm1(r,delta)
    fac=factor(r+1)
    while True:
        w=G.psi(rng.randrange(1,r))
        if all(G.pow(w,(r+1)//q)!=(1,0) for q in fac): break
    g=w
    h=G.pow(g,d)
    M=(r+1)//d
    alpha=n
    pts=[None]*(d+1)
    pw=1
    for j in range(d+1):
        pts[j]=E.smul(pw,P);pw=pw*alpha%r
    CNT['add']=0;CNT['smul']=0
    c0=dict(add=CNT['add'],smul=CNT['smul'])
    RA=None;RB=None
    for k in range(d+1):
        coef=comb(d,k)*pow(delta,k//2,r)%r
        T=E.smul(coef,pts[d-k])
        if k%2==0: RA=E.add(RA,T)
        else: RB=E.add(RB,T)
    asm=dict(add=CNT['add']-c0['add'],smul=CNT['smul']-c0['smul'])
    c1=dict(add=CNT['add'],smul=CNT['smul'])
    m=isqrt(M)+(0 if isqrt(M)**2==M else 1)
    def scale(pair,u):
        a,b=pair
        a2=E.add(E.smul(u[0],a),E.smul(u[1]*delta%r,b))
        b2=E.add(E.smul(u[1],a),E.smul(u[0],b))
        return (a2,b2)
    baby={}
    pr=(RA,E.neg(RB))
    for j in range(m):
        baby.setdefault(pr,j)
        pr=scale(pr,h)
    hm=G.pow(h,-m)
    pg=(RA,RB)
    found=None
    peak=len(baby)
    for k in range(m+1):
        if pg in baby:
            found=baby[pg]+m*k;break
        pg=scale(pg,hm)
    st1=dict(add=CNT['add']-c1['add'],smul=CNT['smul']-c1['smul'])
    c2=dict(add=CNT['add'],smul=CNT['smul'])
    sol=None
    if found is not None:
        zeta=G.pow(g,M)
        base=G.pow(g,found)
        cur=base
        for v in range(d):
            a_v=G.psi_inv(cur)
            if E.smul(a_v,P)==Q: sol=a_v;break
            cur=G.mul(cur,zeta)
    st2=dict(add=CNT['add']-c2['add'],smul=CNT['smul']-c2['smul'])
    return sol,dict(assembly=asm,stage1=st1,stage2=st2,total_add=CNT['add'],total_smul=CNT['smul'],peak_entries=peak)

def cheon_minus(E,r,P,Q,n,d,rng):
    CNT['add']=0;CNT['smul']=0
    fac=factor(r-1)
    while True:
        g=rng.randrange(2,r)
        if all(pow(g,(r-1)//q,r)!=1 for q in fac): break
    R=E.smul(pow(n,d,r),P)
    CNT['add']=0;CNT['smul']=0
    M=(r-1)//d
    h=pow(g,d,r)
    m=isqrt(M)+(0 if isqrt(M)**2==M else 1)
    baby={};pt=P
    for j in range(m):
        baby.setdefault(pt,j)
        pt=E.smul(h,pt)
    hm=pow(h,-m,r)
    G=R;found=None
    for k in range(m+1):
        if G in baby:
            found=baby[G]+m*k;break
        G=E.smul(hm,G)
    peak=len(baby)
    c1=dict(add=CNT['add'],smul=CNT['smul'])
    sol=None
    if found is not None:
        zeta=pow(g,M,r)
        S=E.smul(pow(g,found,r),P)
        m2=isqrt(d)+(0 if isqrt(d)**2==d else 1)
        baby2={};pt=S
        for j in range(m2):
            baby2.setdefault(pt,j)
            pt=E.smul(zeta,pt)
        zm=pow(zeta,-m2,r)
        G=Q
        for k in range(m2+1):
            if G in baby2:
                v=baby2[G]+m2*k
                sol=pow(g,found,r)*pow(zeta,v,r)%r;break
            G=E.smul(zm,G)
        peak=max(peak,len(baby2))
    return sol,dict(total_add=CNT['add'],total_smul=CNT['smul'],peak_entries=peak,stage2_add=CNT['add']-c1['add'])

def bsgs_std(E,r,P,Q):
    CNT['add']=0;CNT['smul']=0
    m=isqrt(r)+(0 if isqrt(r)**2==r else 1)
    baby={};R=None
    for j in range(m):
        baby.setdefault(R,j);R=E.add(R,P)
    mP=R;nmP=E.neg(mP);G=Q;k=0
    while k*m<r+m:
        if G in baby: return baby[G]+k*m,dict(total_add=CNT['add'],total_smul=CNT['smul'],peak_entries=len(baby))
        G=E.add(G,nmP);k+=1
    return None,dict(total_add=CNT['add'],total_smul=CNT['smul'],peak_entries=len(baby))

def slope(xs,ys):
    n=len(xs);mx=sum(xs)/n;my=sum(ys)/n
    return sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)

def main():
    curves,rng=gen_curves(95602)
    solved=0;total=0
    rows=[]
    for c in curves:
        E=c['E'];r=c['r'];P=c['P'];d=c['d'];kind=c['kind']
        for _ in range(3):
            n=rng.randrange(2,r-1);Q=E.smul(n,P)
            total+=1
            row=dict(bits=c['bits'],kind=kind,r=r,d=d)
            if kind=='plus':
                sol,st=cheon_plus(E,r,P,Q,n,d,rng,None)
            else:
                sol,st=cheon_minus(E,r,P,Q,n,d,rng)
            ok=sol is not None and sol==n and E.smul(sol,P)==Q
            row['ok']=bool(ok);row.update(st)
            b,sb=bsgs_std(E,r,P,Q)
            row['base_ok']=bool(b==n);row['base']=sb
            solved+=ok and row['base_ok']
            rows.append(row)
    out={'ok':solved==total==72,'solved':solved,'total':total}
    by={}
    for bits in (22,25,28):
        bb={}
        for kind in ('plus','minus'):
            R=[x for x in rows if x['bits']==bits and x['kind']==kind]
            bb[kind]=dict(n=len(R),solved=sum(x['ok'] for x in R),mean_r=round(sum(x['r'] for x in R)/len(R)),mean_d=round(sum(x['d'] for x in R)/len(R),1),
               mean_add=round(sum(x['total_add'] for x in R)/len(R)),mean_smul=round(sum(x['total_smul'] for x in R)/len(R),1),mean_peak_entries=round(sum(x['peak_entries'] for x in R)/len(R),1))
            if kind=='plus':
                bb[kind]['mean_assembly_smul']=round(sum(x['assembly']['smul'] for x in R)/len(R),1)
                bb[kind]['mean_stage1_smul']=round(sum(x['stage1']['smul'] for x in R)/len(R),1)
                bb[kind]['mean_stage2_smul']=round(sum(x['stage2']['smul'] for x in R)/len(R),1)
                bb[kind]['mean_stage1_add']=round(sum(x['stage1']['add'] for x in R)/len(R))
                pred=[math.sqrt(2*(x['r']+1)/x['d'])+3.5*x['d'] for x in R]
                rat=[x['total_smul']/pr for x,pr in zip(R,pred)]
                bb[kind]['smul_over_model_min']=round(min(rat),3);bb[kind]['smul_over_model_max']=round(max(rat),3);bb[kind]['smul_over_model_mean']=round(sum(rat)/len(rat),3)
        Rb=[x for x in rows if x['bits']==bits]
        bb['baseline']=dict(mean_add=round(sum(x['base']['total_add'] for x in Rb)/len(Rb)),mean_peak_entries=round(sum(x['base']['peak_entries'] for x in Rb)/len(Rb)),mean_over_sqrt_r=round(sum(x['base']['total_add']/math.sqrt(x['r']) for x in Rb)/len(Rb),3))
        by[str(bits)]=bb
    out['by_bits']=by
    xs=[math.log2(by[str(b)]['plus']['mean_r']) for b in (22,25,28)]
    ys=[math.log2(by[str(b)]['plus']['mean_add']) for b in (22,25,28)]
    out['cheon_plus_loglog_slope_add_vs_r']=round(slope(xs,ys),3)
    yb=[math.log2(by[str(b)]['baseline']['mean_add']) for b in (22,25,28)]
    out['baseline_loglog_slope_add_vs_r']=round(slope(xs,yb),3)
    cross=None
    for b in (22,25,28):
        if by[str(b)]['plus']['mean_add']<by[str(b)]['baseline']['mean_add']: cross=b;break
    out['crossover_bits_plus_beats_baseline_in_additions']=cross
    out['cheon_plus_over_minus_add']={str(b):round(by[str(b)]['plus']['mean_add']/by[str(b)]['minus']['mean_add'],3) for b in (22,25,28)}
    sp=slope(xs,ys);sb=slope(xs,yb)
    ap=sum(ys)/3-sp*sum(xs)/3;ab=sum(yb)/3-sb*sum(xs)/3
    if sb!=sp:
        xc=(ab-ap)/(sp-sb)
        out['extrapolated_crossover_log2_r']=round(xc,1)
    ym=[math.log2(by[str(b)]['minus']['mean_add']) for b in (22,25,28)]
    xm=[math.log2(by[str(b)]['minus']['mean_r']) for b in (22,25,28)]
    sm=slope(xm,ym);am=sum(ym)/3-sm*sum(xm)/3
    out['cheon_minus_loglog_slope_add_vs_r']=round(sm,3)
    if sm!=sb: out['extrapolated_crossover_log2_r_minus']=round((ab-am)/(sm-sb),1)
    out['cheon_minus_over_baseline_add']={str(b):round(by[str(b)]['minus']['mean_add']/by[str(b)]['baseline']['mean_add'],3) for b in (22,25,28)}
    out['cheon_plus_over_baseline_add']={str(b):round(by[str(b)]['plus']['mean_add']/by[str(b)]['baseline']['mean_add'],3) for b in (22,25,28)}
    out['oracle_inputs_excluded_from_counts']=True
    out['no_sub_sqrt_without_aux_claim']=True
    print('ECDLP_RESULT_JSON: '+json.dumps(out))
main()
