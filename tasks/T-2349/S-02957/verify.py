import json, math, random
M=(1<<64)-1
def sm(x):
    x=(x+0x9e3779b97f4a7c15)&M; x=((x^(x>>30))*0xbf58476d1ce4e5b9)&M
    x=((x^(x>>27))*0x94d049bb133111eb)&M; return x^(x>>31)
def is_prime(n):
    if n<2: return False
    for q in [2,3,5,7,11,13,17,19,23,29,31,37]:
        if n%q==0: return n==q
    d=n-1; s=0
    while d%2==0: d//=2; s+=1
    for a in [2,3,5,7,11,13,17,19,23,29,31,37]:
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
    x1,y1=P; x2,y2=Q
    if x1==x2 and (y1+y2)%p==0: return None
    lam=((3*x1*x1)*pow(2*y1,-1,p) if P==Q else (y2-y1)*pow(x2-x1,-1,p))%p
    x3=(lam*lam-x1-x2)%p; return (x3,(lam*(x1-x3)-y1)%p)
def mul(k,P,p):
    R=None
    while k:
        if k&1: R=add(R,P,p)
        P=add(P,P,p); k>>=1
    return R
def certify(cv):
    p,r,b,P=cv['p'],cv['r'],cv['b'],tuple(cv['P'])
    assert is_prime(p) and is_prime(r)
    assert (P[1]*P[1]-(P[0]**3+b))%p==0
    assert mul(r,P,p) is None
def scalar_replay(r,n,seed,J,mode,db=11):
    # bit-identical Python replica of scalar2349.c
    JA=[];JB=[];JD=[]
    for j in range(J):
        s=sm(seed^(0x4a554d50+j*0x100000001b3))
        ja=1+sm(s)%(r-2); jb=1+sm(s^0xabcdef)%(r-2)
        JA.append(ja); JB.append(jb); JD.append((ja+jb*n)%r)
    ws=[]
    for i in range(16):
        rng=sm(seed^(0x57414c4b+i*0x9e3779b97f4a7c15))
        rng=(rng+0x9e3779b97f4a7c15)&M; a=1+sm(rng)%(r-2)
        rng=(rng+0x9e3779b97f4a7c15)&M; b=1+sm(rng)%(r-2)
        ws.append([ (a+b*n)%r, a, b, [None]*4, 0])
    dp={}; steps=0; lag2=0; logJ=J.bit_length()-1
    cap=int(8.0*math.sqrt(r)); wcap=int(math.sqrt(r))
    while steps<cap:
        for w in ws:
            s,a,b,hist,wsteps=w
            if mode==1 and s>r-s: s=r-s; a=(-a)%r; b=(-b)%r
            rep=s; cyc=False
            if hist[1]==rep: lag2+=1; cyc=True
            elif hist[2]==rep or hist[3]==rep: cyc=True
            if rep&((1<<db)-1)==0:
                if rep in dp:
                    a2,b2=dp[rep]
                    if (a2,b2)!=(a,b) and b!=b2:
                        k=((a2-a)*pow(b-b2,-1,r))%r
                        return steps,k,lag2
                else: dp[rep]=(a,b)
            idx=sm(rep^0x9e3779b97f4a7c15)>>(64-logJ)
            if cyc: idx=(idx+1)%J
            w[0]=(s+JD[idx])%r; w[1]=(a+JA[idx])%r; w[2]=(b+JB[idx])%r
            w[3]=[rep]+hist[:3]; w[4]=wsteps+1; steps+=1
            if w[4]>=wcap: raise AssertionError('walker cap in replay')
    raise AssertionError('replay trapped')
def ec_replay(cv,n,seed,J,mode,db=6):
    p,r,P=cv['p'],cv['r'],tuple(cv['P']); Q=mul(n,P,p)
    jumps=[]
    for j in range(J):
        s=sm(seed^(0x4a554d50+j*0x100000001b3))
        ja=1+sm(s)%(r-2); jb=1+sm(s^0xabcdef)%(r-2)
        jumps.append((ja,jb,add(mul(ja,P,p),mul(jb,Q,p),p)))
    ws=[]
    for i in range(8):
        rng=sm(seed^(0x57414c4b+i*0x9e3779b97f4a7c15))
        rng=(rng+0x9e3779b97f4a7c15)&M; a=1+sm(rng)%(r-2)
        rng=(rng+0x9e3779b97f4a7c15)&M; b=1+sm(rng)%(r-2)
        ws.append([add(mul(a,P,p),mul(b,Q,p),p),a,b,[None]*4])
    dp={}; steps=0; logJ=J.bit_length()-1
    while steps<200000:
        for w in ws:
            W,a,b,hist=w; x,y=W
            if mode==1 and y>p-y: y=p-y; a=(-a)%r; b=(-b)%r; W=(x,y)
            cyc = hist[1]==x or hist[2]==x or hist[3]==x
            if x&((1<<db)-1)==0:
                key=(x, 1 if y*2>p else 0)
                if key in dp:
                    a2,b2=dp[key]
                    if (a2,b2)!=(a,b) and b!=b2:
                        return steps,((a2-a)*pow(b-b2,-1,r))%r
                else: dp[key]=(a,b)
            idx=sm(x^0x9e3779b97f4a7c15)>>(64-logJ)
            if cyc: idx=(idx+1)%J
            ja,jb,JP=jumps[idx]
            w[0]=add(W,JP,p); w[1]=(a+ja)%r; w[2]=(b+jb)%r; w[3]=[x]+hist[:3]; steps+=1
    raise AssertionError('ec replay trapped')
def main():
    curves=json.load(open('curves2349.json'))
    for cv in curves['curves40']: certify(cv)
    certify(curves['curve24'])
    data=json.load(open('data2349_ship.json'))['pairs']
    assert len(data)==3600
    out={"curves_certified":11,"pairs":3600,"solves":7200}
    for J in (64,1024,4096):
        ps=[d for d in data if d[2]==J]
        assert len(ps)==1200
        s0=sum(d[3] for d in ps); s1=sum(d[4] for d in ps)
        keep=[d for d in ps if not d[10] and not d[11]]
        rng=random.Random(2349+J); boots=[]
        for _ in range(4000):
            b0=b1=0
            for _ in range(len(ps)):
                d=ps[rng.randrange(len(ps))]; b0+=d[3]; b1+=d[4]
            boots.append(b1/b0)
        boots.sort()
        out[f"J{J}"]={
            "ratio":round(s1/s0,4),
            "ci95":[round(boots[100],4),round(boots[3899],4)],
            "ratio_excl_trapped":round(sum(d[4] for d in keep)/sum(d[3] for d in keep),4),
            "mean_plain_sqrtr":round(sum(d[3]/math.sqrt(curves['curves40'][d[0]]['r']) for d in ps)/len(ps),4),
            "mean_neg_sqrtr":round(sum(d[4]/math.sqrt(curves['curves40'][d[0]]['r']) for d in ps)/len(ps),4),
            "trapped_plain":sum(d[10] for d in ps),"trapped_neg":sum(d[11] for d in ps),
            "lag2_neg_per_1e5":round(1e5*sum(d[7] for d in ps)/s1,1),
            "lag2_plain_total":sum(d[14] for d in ps),
            "kok_plain":sum(d[12] for d in ps),"kok_neg":sum(d[13] for d in ps)}

    # EC control arms (fix for S-02955 review): J=256 reproduces S-02054, J=64 genuine EC
    ec=json.load(open('data2349ec_ship.json'))
    for J in (64,256):
        ps=ec[f'J{J}']; assert len(ps)==400
        s0=sum(d[2] for d in ps); s1=sum(d[3] for d in ps)
        rng=random.Random(9900+J); boots=[]
        for _ in range(4000):
            b0=b1=0
            for _ in range(len(ps)):
                d=ps[rng.randrange(len(ps))]; b0+=d[2]; b1+=d[3]
            boots.append(b1/b0)
        boots.sort()
        out[f"EC_J{J}"]={
            "pairs":400,"ratio":round(s1/s0,4),
            "ci95":[round(boots[100],4),round(boots[3899],4)],
            "mean_plain_sqrtr":round(sum(d[2]/math.sqrt(curves['curves40'][d[0]]['r']) for d in ps)/len(ps),4),
            "mean_neg_sqrtr":round(sum(d[3]/math.sqrt(curves['curves40'][d[0]]['r']) for d in ps)/len(ps),4),
            "lag2_neg_per_1e5":round(1e5*sum(d[5] for d in ps)/s1,1),
            "lag2_plain_total":sum(d[4] for d in ps),
            "kok_plain":sum(d[6] for d in ps),"kok_neg":sum(d[7] for d in ps),
            "useless_neg_per_solve":round(sum(d[8] for d in ps)/len(ps),2),
            "capped_plain":sum(d[9] for d in ps),"capped_neg":sum(d[10] for d in ps)}
    # regenerate one instance and replay scalar engine bit-identically vs shipped record
    ci,ti=0,0
    rng=random.Random(23490000+ci); insts=[]
    for t in range(120):
        insts.append((rng.randrange(1,curves['curves40'][ci]['r']-1),rng.randrange(1<<62)))
    n,seed=insts[ti]
    rec=[d for d in data if d[0]==ci and d[1]==ti and d[2]==1024][0]
    steps,k,lag2=scalar_replay(curves['curves40'][ci]['r'],n,seed,1024,1)
    assert k==n and steps==rec[4] and lag2==rec[7],(steps,rec,lag2)
    out["scalar_replay_steps_match"]=steps
    for mode in (0,1):
        steps,k=ec_replay(curves['curve24'],1234567,987654321,64,mode)
        assert k==1234567
        out[f"ec_replay_mode{mode}_steps"]=steps
    print(json.dumps(out,sort_keys=True))
if __name__=='__main__':
    main()
