import json, math, random
MASK=(1<<64)-1
def mix(x):
    x=(x+0x9E3779B97F4A7C15)&MASK
    x=((x^(x>>30))*0xBF58476D1CE4E5B9)&MASK
    x=((x^(x>>27))*0x94D049BB133111EB)&MASK
    return x^(x>>31)
def model(theta,lam,L,s):
    u=1-theta-lam
    G=(1-u**L)/(1-u)
    D=(1-(L+1)*u**L+L*u**(L+1))/(1-u)**2
    E=s+theta*D+L*(lam*G+u**L)
    Y=theta*G
    return E/Y, E, Y
def Rlimit(alpha,p,sigma,theta):
    x=alpha/(1-p); z=math.exp(-x)
    return ((1-p)+(sigma/(1-p)+p*x)/(1-z))/theta
def xstar(p,sigma):
    K=sigma/(p*(1-p)); lo,hi=1e-9,60.0
    for _ in range(200):
        mid=(lo+hi)/2
        if math.exp(mid)-1-mid<K: lo=mid
        else: hi=mid
    return lo
def sim_hazard(theta,lam,L,s,n,rng):
    cost=0; dps=0; costs=[]
    for _ in range(n):
        c=s; got=0
        for k in range(1,L+1):
            r=rng.random()
            if r<theta: c+=k; got=1; break
            if r<theta+lam: c+=L; break
        else: c+=L
        costs.append(c); dps+=got
    return costs,dps
def ratio_se(costs,ys):
    n=len(costs); mc=sum(costs)/n; my=sum(ys)/n; R=mc/my
    v=sum((c-R*y)**2 for c,y in zip(costs,ys))/(n-1)
    return R, (v/n)**.5/my
def part_a():
    rng=random.Random(5); rows=[]; allok=True
    for theta,lam,alpha,s in ((1/128,1/64,3.0,40),(1/128,1/256,5.0,20),(1/64,1/32,2.0,60),(1/256,1/128,4.0,30),(1/128,0.0,2.0,40),(1/128,1/32,6.0,10)):
        L=int(alpha/theta); n=60000
        costs=[];ys=[]
        for _ in range(n):
            c=s; got=0
            for k in range(1,L+1):
                r=rng.random()
                if r<theta: c+=k; got=1; break
                if r<theta+lam: c+=L; break
            else: c+=L
            costs.append(c); ys.append(got)
        Rm,se=ratio_se(costs,ys); Rt=model(theta,lam,L,s)[0]
        z=(Rm-Rt)/se; allok&=abs(z)<3.5; rows.append(round(z,2))
    return allok,rows
# ---- EC trail experiment ----
def is_prime(n):
    if n<2: return False
    i=2
    while i*i<=n:
        if n%i==0: return False
        i+=1
    return True
def find_prime(start):
    p=start
    while not(p%12==7 and is_prime(p)): p+=1
    return p
class Curve:
    def __init__(s,p,a,b,w):
        s.p,s.a,s.b,s.w=p,a,b,w
        g=2
        while True:
            beta=pow(g,(p-1)//3,p)
            if beta!=1: break
            g+=1
        s.beta=beta; s.beta2=beta*beta%p
    def rand_point(s,rng):
        p=s.p
        while True:
            x=rng.randrange(p); r=(x**3+s.a*x+s.b)%p
            if r and pow(r,(p-1)//2,p)==1: return (x,pow(r,(p+1)//4,p))
    def add(s,P,Q):
        p=s.p
        if P[0]==Q[0]:
            if (P[1]+Q[1])%p==0: return None
            l=(3*P[0]*P[0]+s.a)*pow(2*P[1],-1,p)%p
        else: l=(Q[1]-P[1])*pow(Q[0]-P[0],-1,p)%p
        x=(l*l-P[0]-Q[0])%p; return (x,(l*(P[0]-x)-P[1])%p)
    def canon(s,P):
        p=s.p; y=P[1] if P[1]<=p-P[1] else p-P[1]
        if s.w==2: return (P[0],y)
        x=P[0]; return (min(x,x*s.beta%p,x*s.beta2%p),y)
def trails(cv,theta,nt,cap,rng,LW=32):
    T=[cv.rand_point(rng) for _ in range(LW)]; salt=rng.getrandbits(64); thr=int(theta*(1<<64))
    out=[]
    for _ in range(nt):
        P=cv.canon(cv.rand_point(rng)); n=0; res=None
        while n<cap:
            Q=cv.add(P,T[mix(P[0]^salt^0x55)%LW]); n+=1
            if Q is None: break
            P=cv.canon(Q)
            if mix(P[0]^salt)<thr: res=n; break
        out.append(res)
    return out
def part_b():
    theta=2.0**-7; s=30; rows=[]; allok=True; worst=0.0; am=0
    for name,w,a,b,p0 in (("generic_w2",2,1,3,1<<20),("j0_w2",2,0,7,(1<<20)+5000),("j0_w6",6,0,5,(1<<20)+9000)):
        p=find_prime(p0); cv=Curve(p,a,b,w); rng=random.Random(p+w)
        capbig=int(30/theta); tr=trails(cv,theta,1200,capbig,rng)
        notr=[t for t in tr if t is None]; pt=len(notr)/len(tr)
        steps=sum(t if t is not None else capbig for t in tr)
        lam=theta*pt/(1-pt) if pt<1 else 1.0
        best=None; mbest=None; maxz=0.0
        for alpha in (0.25,0.35,0.5,0.7,1,2,4,8):
            L=int(alpha/theta); costs=[];ys=[]
            for t in tr:
                if t is not None and t<=L: costs.append(s+t); ys.append(1)
                else: costs.append(s+L); ys.append(0)
            Rm,se=ratio_se(costs,ys); Rt=model(theta,lam,L,s)[0]
            rel=abs(Rm-Rt)/Rt; z=(Rm-Rt)/se; maxz=max(maxz,abs(z)); worst=max(worst,rel)
            if best is None or Rm<best[1]: best=(alpha,Rm)
            if mbest is None or Rt<mbest[1]: mbest=(alpha,Rt)
        pm=pt; sig=s*theta
        xs=xstar(pm,sig) if 0<pm<1 else float('nan'); astar=(1-pm)*xs
        rows.append(dict(curve=name,p=p,trap_frac=round(pt,3),max_abs_z=round(maxz,2),best_alpha_grid=best[0],model_best_alpha_grid=mbest[0],alpha_star_model=round(astar,2)))
        allok&=maxz<4.0
        am+=int(best[0]==mbest[0])
    return allok,rows,worst,am
def main():
    okA,zA=part_a(); okB,rowsB,worst,am=part_b()
    for r in rowsB: print(r)
    print("part A z-scores",zA)
    xs_tab=[(p,round(xstar(p,0.25)*(1-p),3)) for p in (0.05,0.2,0.5,0.8)]
    print("alpha*(p) at sigma=0.25",xs_tab)
    out=dict(ok=bool(okA and okB),partA_cases=len(zA),partB_curves=len(rowsB),partB_worst_rel_err_lt_10pct=bool(worst<0.10),argmin_grid_matches=am)
    print(json.dumps(out))
main()
