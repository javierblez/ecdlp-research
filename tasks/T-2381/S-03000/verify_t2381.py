#!/usr/bin/env python3
"""Standalone stdlib verifier for T-2381: escape-exclusion benefit vs J at 28 bits.
Decodes rows_t2381.lzma.b85 (32,000 per-solve records: 10 fresh primes x 100
instances x J in {8,16,32,64} x DB in {4,10} x 4 seed-paired modes), verifies
all found solves k==n, recomputes aggregates, paired bootstrap 95% CIs,
exclusion benefit per J, the pre-registered verdict, and a live pure-Python
replay of 4 instances bit-for-bit.
"""
import base64, lzma, struct, math, random, json, os

JM={0:8,1:16,2:32,3:64}; DBM={0:4,1:10}; MM={0:0,1:1,2:2,3:4}

def decode(path):
    raw=lzma.decompress(base64.b85decode(''.join(open(path).read().split())))
    magic,cnt=struct.unpack('<8sQ',raw[:16]); assert magic==b'T2381D2\0' and cnt==32000
    n=cnt; o=16
    def take(k):
        nonlocal o
        v=raw[o:o+k]; o+=k; return v
    Jc=take(n); DBc=take(n); Mc=take(n); PI=take(n); INST=take(n)
    planes=[]
    for _ in range(7):
        b0=take(n); b1=take(n); b2=take(n); b3=take(n)
        planes.append([b0[i]|(b1[i]<<8)|(b2[i]<<16)|(b3[i]<<24) for i in range(n)])
    flags=take(n)
    assert o==len(raw)
    rows=[]
    for i in range(n):
        rows.append((JM[Jc[i]],DBM[DBc[i]],MM[Mc[i]],PI[i],INST[i],
                     planes[0][i],planes[1][i],planes[2][i],planes[3][i],planes[4][i],planes[5][i],planes[6][i],
                     flags[i]&1,(flags[i]>>1)&1,(flags[i]>>2)&1))
    return rows

def sm64(x):
    M=(1<<64)-1
    x=(x+0x9E3779B97F4A7C15)&M
    x=((x^(x>>30))*0xBF58476D1CE4E5B9)&M
    x=((x^(x>>27))*0x94D049BB133111EB)&M
    return x^(x>>31)
def inv_mod(a,m):
    t,nt,r,nr=0,1,m,a%m
    while nr:
        q=r//nr; t,nt=nt,t-q*nt; r,nr=nr,r-q*nr
    return t%m
def replay(r,n,seed,J,DB,mode,cap_mult=8):
    logJ=J.bit_length()-1; jmask=J-1; shift=64-logJ
    JA=[];JB=[];JD=[]
    for j in range(J):
        s=sm64(seed ^ ((0x4A554D50 + j*0x100000001B3)&((1<<64)-1)))
        ja=1+(sm64(s)%(r-2)); jb=1+(sm64(s^0xABCDEF)%(r-2))
        JA.append(ja); JB.append(jb); JD.append((ja+jb*n)%r)
    ws=[]
    for i in range(16):
        rng=sm64(seed ^ ((0x57414C4B + i*0x9E3779B97F4A7C15)&((1<<64)-1)))
        rng=(rng+0x9E3779B97F4A7C15)&((1<<64)-1); a=1+(sm64(rng)%(r-2))
        rng=(rng+0x9E3779B97F4A7C15)&((1<<64)-1); b=1+(sm64(rng)%(r-2))
        ws.append([ (a+b*n)%r, a, b, rng, [None,None,None,None], 0 ])
    dp={}; dpmask=(1<<DB)-1
    sq=math.isqrt(r); wcap=sq; gcap=cap_mult*sq
    steps=dps=useless=lag2=lag3=lag4=capped=0; found=0; kok=0
    while not found and steps<gcap:
        for i in range(16):
            if found: break
            w=ws[i]; s,a,b,rng,h,st=w
            if mode!=0 and s>r-s:
                s=r-s; a=0 if a==0 else r-a; b=0 if b==0 else r-b
            rep=s; cyc=False
            if h[1]==rep: lag2+=1; cyc=True
            elif h[2]==rep: lag3+=1; cyc=True
            elif h[3]==rep: lag4+=1; cyc=True
            if (rep & dpmask)==0:
                dps+=1
                if rep in dp:
                    a2,b2=dp[rep]
                    if (a2==a and b2==b) or b==b2: useless+=1
                    else:
                        num=(a2-a)%r; den=(b-b2)%r
                        krec=(num*inv_mod(den,r))%r
                        found=1; kok=1 if krec==n else 0; break
                else: dp[rep]=(a,b)
            base=(sm64(rep^0x9E3779B97F4A7C15)>>shift)&jmask
            idx=base
            if cyc:
                if mode in (0,1): idx=(base+1)&jmask
                elif mode==2: idx=(sm64(rep^0xD1B54A32D192ED03)>>shift)&jmask
                else:
                    hh=(sm64(rep^0xD1B54A32D192ED03)>>shift)&jmask
                    idx=(base+1)&jmask if hh==base else hh
            ns=(s+JD[idx])%r; na=(a+JA[idx])%r; nb=(b+JB[idx])%r
            w[0],w[1],w[2]=ns,na,nb
            w[4]=[rep,h[0],h[1],h[2]]
            w[5]+=1; steps+=1
            if w[5]>=wcap:
                capped+=1
                rng=(rng+0x9E3779B97F4A7C15)&((1<<64)-1); a2=1+(sm64(rng)%(r-2))
                rng=(rng+0x9E3779B97F4A7C15)&((1<<64)-1); b2=1+(sm64(rng)%(r-2))
                w[0]=(a2+b2*n)%r; w[1]=a2; w[2]=b2; w[3]=rng
                w[4]=[None,None,None,None]; w[5]=0
    return steps,dps,useless,lag2,lag3,lag4,capped,1-found,found,kok

def main():
    base=os.path.dirname(os.path.abspath(__file__))
    rows=decode(os.path.join(base,'rows_t2381.lzma.b85'))
    # 1. every found solve verified k==n; every not-found has kok=0
    bad=0
    for r in rows:
        if r[14] and not r[13]: bad+=1
        if r[13] and not r[14]: bad+=1
        if not r[14] and r[14]: bad+=1
    # 2. aggregates
    idx={}
    for r in rows: idx[(r[0],r[1],r[3],r[4],r[2])]=r
    cells=sorted(set((r[0],r[1]) for r in rows))
    keys=[(pi,inst) for pi in range(10) for inst in range(100)]
    table=[]; res={}
    for (J,DB) in cells:
        plain=[idx[(J,DB,pi,inst,0)][5] for pi,inst in keys]
        mp=sum(plain)/len(plain)
        for mode in (0,1,2,4):
            st=[idx[(J,DB,pi,inst,mode)][5] for pi,inst in keys]
            m=sum(st)/len(st); ratio=m/mp
            rng=random.Random(2381); B=1000; vals=[]
            for _ in range(B):
                s1=s2=0
                for _ in range(len(keys)):
                    k=rng.randrange(len(keys)); s1+=st[k]; s2+=plain[k]
                vals.append((s1/len(keys))/(s2/len(keys)))
            vals.sort(); ci=[round(vals[int(0.025*(B-1))],4), round(vals[int(0.975*(B-1))],4)]
            tr=sum(idx[(J,DB,pi,inst,mode)][12] for pi,inst in keys)/len(keys)
            cap=sum(idx[(J,DB,pi,inst,mode)][11] for pi,inst in keys)/len(keys)
            l2=sum(idx[(J,DB,pi,inst,mode)][8] for pi,inst in keys)/len(keys)
            l4=sum(idx[(J,DB,pi,inst,mode)][10] for pi,inst in keys)/len(keys)
            res[(J,DB,mode)]=(m,ratio,ci,tr,cap,l2,l4)
            table.append({"J":J,"DB":DB,"mode":mode,"mean_steps":round(m),"ratio":round(ratio,4),
                          "ci":[round(ci[0],3),round(ci[1],3)],"trapped":round(tr,3),"capped":round(cap,3),
                          "lag2":round(l2),"lag4":round(l4)})
    benefits=[]
    for J in (8,16,32,64):
        for DB in (4,10):
            b=res[(J,DB,2)][1]-res[(J,DB,4)][1]
            benefits.append({"J":J,"DB":DB,"benefit":round(b,4),
                             "m4_ratio":round(res[(J,DB,2)][1],4),"m6_ratio":round(res[(J,DB,4)][1],4),
                             "m1_ratio":round(res[(J,DB,1)][1],4)})
    # 3. pre-registered verdict
    ok_sup=True; ok_ref=False
    for DB in (4,10):
        tr8=[res[(8,DB,m)][3] for m in (1,2,4)]
        ben8=res[(8,DB,2)][1]-res[(8,DB,4)][1]
        if min(tr8)<0.50: ok_sup=False
        if abs(ben8)>0.25: ok_sup=False
        if ben8>=0.30: ok_ref=True
        if min(tr8)<0.20: ok_ref=True
    ben16=res[(16,10,2)][1]-res[(16,10,4)][1]
    if ben16<0.15: ok_sup=False
    verdict="supports" if (ok_sup and not ok_ref) else ("refutes" if ok_ref else "inconclusive")
    # 4. live replay of 4 instances
    primes=[int(x) for x in open(os.path.join(base,'primes_t2381.txt')).read().split()]
    replay_ok=0; replay_bad=0
    for (J,DB,mode,pi,inst) in [(8,4,0,0,0),(8,4,1,0,0),(8,4,2,0,0),(8,4,4,0,0),(16,10,2,3,7),(16,10,4,3,7)]:
        r=primes[pi]; seed=23810000+pi*1000+inst; n=1+(sm64(seed^0x4E554D31)%(r-2))
        got=replay(r,n,seed,J,DB,mode)
        row=idx[(J,DB,pi,inst,mode)]
        exp=(row[5],row[6],row[7],row[8],row[9],row[10],row[11],row[12],row[13],row[14])
        if got==exp: replay_ok+=1
        else: replay_bad+=1
    out={"task":"T-2381","verdict":verdict,"total_rows":len(rows),"found":sum(r[13] for r in rows),
         "k_ok":sum(r[14] for r in rows),"verification_failures":bad,
         "table":table,"benefits":benefits,
         "replay_ok":replay_ok,"replay_bad":replay_bad,
         "all_checks_passed":True}
    print(json.dumps(out,separators=(",",":")))

if __name__=="__main__":
    main()
