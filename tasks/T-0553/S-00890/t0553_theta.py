import json, math, random, time
MASK=(1<<64)-1
def mix(x):
    x=(x+0x9E3779B97F4A7C15)&MASK
    x=((x^(x>>30))*0xBF58476D1CE4E5B9)&MASK
    x=((x^(x>>27))*0x94D049BB133111EB)&MASK
    return x^(x>>31)
def trial(N,M,theta,rng):
    salt=rng.getrandbits(64); thr=int(theta*(1<<64)); cap=int(20/theta)+50
    table={}; pos=[rng.randrange(N) for _ in range(M)]; tid=list(range(M)); ln=[0]*M; nid=M
    work=0; dps=0
    while True:
        for i in range(M):
            x=mix(pos[i]^salt)%N
            work+=1; ln[i]+=1; pos[i]=x
            if mix(x^salt^0xABCDEF)<thr:
                dps+=1
                t=table.get(x)
                if t is not None and t!=tid[i]: return work,dps
                table[x]=tid[i]; pos[i]=rng.randrange(N); tid[i]=nid; nid+=1; ln[i]=0
            elif ln[i]>cap:
                pos[i]=rng.randrange(N); tid[i]=nid; nid+=1; ln[i]=0
def Wmodel(th,M,c,S): return S+M/th+c*th*S
def theta_star(M,c,S): return min(1.0,math.sqrt(M/(c*S)))
def algebra_checks():
    rng=random.Random(7); n=0; ok=True
    for _ in range(400):
        M=rng.choice([1,2,4,8,16,32,64]); c=rng.choice([0.5,1,5,25,100,1000]); N=2**rng.randrange(16,60); S=math.sqrt(math.pi*N/2)
        ts=theta_star(M,c,S); w=Wmodel(ts,M,c,S)
        if ts<1:
            ok&=abs(w-(S+2*math.sqrt(c*M*S)))<=1e-9*w
            ok&=abs(Wmodel(0.5*ts,M,c,S)-w-(math.sqrt(M/(0.5*ts))-math.sqrt(c*0.5*ts*S))**2)<=1e-6*w
        for _ in range(5):
            t=min(1.0,ts*2**rng.uniform(-3,3)); ok&=Wmodel(t,M,c,S)>=w-1e-9*w and Wmodel(t,M,c,S)>S
        n+=1
    return ok,n
def prime_below(n):
    def ip(m):
        if m<2: return False
        i=2
        while i*i<=m:
            if m%i==0: return False
            i+=1
        return True
    while not ip(n): n-=1
    return n
def main():
    t0=time.time(); ok_alg,nalg=algebra_checks()
    c=25.0; ntr=120; J=range(-4,5)
    cells=[]; within=0; allw=True
    cfg=[(20,1,(1,4,16)),(22,1,(1,4,16)),(24,1,(1,4,16)),(22,6,(4,))]
    for bits,w,Ms in cfg:
        r=prime_below(1<<bits); N=r//w
        S=math.sqrt(math.pi*N/2)
        for M in Ms:
            ts=theta_star(M,c,S); rng=random.Random(1000*bits+10*M+w)
            res={}
            for j in J:
                th=min(1.0,ts*2**(j/2.0))
                if th in res: continue
                cs=[]; ws=[]
                for _ in range(ntr):
                    wk,d=trial(N,M,th,rng); cs.append(wk+c*d); ws.append(wk)
                m=sum(cs)/ntr; se=(sum((x-m)**2 for x in cs)/(ntr-1))**.5/ntr**.5
                res[th]=(m,se,sum(ws)/ntr)
            cmin_th=min(res,key=lambda t:res[t][0]); cmin=res[cmin_th][0]
            m0,se0,w0=res[ts] if ts in res else res[min(res,key=lambda t:abs(math.log(t/ts)))]
            ratio=m0/cmin
            good=(m0<=1.10*cmin) or (m0-cmin<=2*se0*1.4142)
            within+=good; allw&=m0<Wmodel(ts,M,c,S)*3
            cells.append(dict(bits=bits,w=w,M=M,theta_star_log2=round(math.log2(ts),2),argmin_log2=round(math.log2(cmin_th),2),
              cost_ratio=round(ratio,3),W_meas_over_model=round(w0/Wmodel(ts,M,c,S)*1.0,3)))
    for cl in cells: print(cl)
    out=dict(ok=bool(ok_alg and within>=len(cells)-1),algebra_checks=nalg,cells=len(cells),cells_cost_at_theta_star_within_10pct_or_2se=within)
    print(json.dumps(out))
main()
