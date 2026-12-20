import json, math, random, zlib, base64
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
def scalar_replay(r,n,seed,J,mode,db):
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
        ws.append([(a+b*n)%r,a,b,[None]*4,0])
    dp={}; steps=0; logJ=J.bit_length()-1
    cap=int(8.0*math.sqrt(r)); wcap=int(math.sqrt(r))
    while steps<cap:
        for w in ws:
            s,a,b,hist,wsteps=w
            if mode==1 and s>r-s: s=r-s; a=(-a)%r; b=(-b)%r
            rep=s; cyc=(hist[1]==rep or hist[2]==rep or hist[3]==rep)
            if rep&((1<<db)-1)==0:
                if rep in dp:
                    a2,b2=dp[rep]
                    if (a2,b2)!=(a,b) and b!=b2:
                        return steps,((a2-a)*pow(b-b2,-1,r))%r
                else: dp[rep]=(a,b)
            idx=sm(rep^0x9e3779b97f4a7c15)>>(64-logJ)
            if cyc: idx=(idx+1)%J
            w[0]=(s+JD[idx])%r; w[1]=(a+JA[idx])%r; w[2]=(b+JB[idx])%r
            w[3]=[rep]+hist[:3]; w[4]=wsteps+1; steps+=1
            if w[4]>=wcap: raise AssertionError('walker cap in replay')
    raise AssertionError('replay trapped')
def main():
    ship=json.loads(zlib.decompress(base64.b85decode(open('data2354.txt','rb').read())))  # zlib+base85 packed per-pair records
    primes=ship['primes']; assert len(primes)==5 and all(is_prime(r) for r in primes)
    out={"primes":5,"pairs_per_db":2500,"solves":25000}
    rng=random.Random(2354); means={}
    for db in (4,6,8,10,12):
        ps=ship['pairs'][str(db)]; assert len(ps)==2500
        mp=sum(p[0] for p in ps)/len(ps); mn=sum(p[1] for p in ps)/len(ps)
        means[db]=(mp,mn); boots=[]
        for _ in range(2000):
            b0=b1=0
            for _ in range(len(ps)):
                p=ps[rng.randrange(len(ps))]; b0+=p[0]; b1+=p[1]
            boots.append(b1/b0)
        boots.sort()
        keep=[p for p in ps if not p[2] and not p[3]]
        out[f"DB{db}"]={"mean_plain":round(mp,1),"mean_neg":round(mn,1),
            "ratio":round(mn/mp,4),"ci95":[round(boots[50],4),round(boots[1949],4)],
            "ratio_excl_trapped":round(sum(p[1] for p in keep)/sum(p[0] for p in keep),4),
            "trapped_plain":sum(p[2] for p in ps),"trapped_neg":sum(p[3] for p in ps),
            "kok_plain":sum(p[4] for p in ps),"kok_neg":sum(p[5] for p in ps)}
    fits={}
    for idx,key in ((0,'plain'),(1,'neg')):
        xs=[2**db for db in (4,6,8,10,12)]; ys=[means[db][idx] for db in (4,6,8,10,12)]
        mx=sum(xs)/5; my=sum(ys)/5
        c=sum((x-mx)*(y-my) for x,y in zip(xs,ys))/sum((x-mx)**2 for x in xs)
        base=my-c*mx; fits[key]=(base,c)
        out[key+"_fit"]={"base":round(base,1),"c":round(c,3),
            "resid":[round(y-(base+c*x),1) for x,y in zip(xs,ys)]}
    out["c_ratio"]=round(fits['neg'][1]/fits['plain'][1],3)
    # regenerate instance ci=0,ti=0 and replay both modes at DB=8 vs shipped record
    rng2=random.Random(23540000); n=rng2.randrange(1,primes[0]-1); seed=rng2.randrange(1<<62)
    rec=ship['pairs']['8'][0]
    for mode in (0,1):
        steps,k=scalar_replay(primes[0],n,seed,256,mode,8)
        assert k==n and steps==rec[mode],(mode,steps,rec)
    out["replay_steps_match"]=[rec[0],rec[1]]
    print(json.dumps(out,sort_keys=True))
if __name__=='__main__':
    main()
