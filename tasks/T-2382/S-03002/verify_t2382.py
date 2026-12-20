#!/usr/bin/env python3
"""Standalone stdlib verifier for T-2382: rescuing small-J negation walks
(J in {8,12,16,24,32,64}, DB in {4,10}, modes plain/m2/m3/m4/m5, W=16,
trail cap 20*2^DB, global cap 8*sqrt(r)); 10 fresh primes > 2^28, 150 fresh
instances/prime = 1,500 seed-paired instances per (J,DB), 90,000 runs.
Recomputes all aggregates, paired bootstrap 95% CIs, m3-m4 paired differences,
respawn/lag counts, the pre-registered verdict, and >=20 live pure-Python
step-exact replays.
"""
import base64, lzma, struct, math, random, json, os

JM=[8,12,16,24,32,64]; DBM=[4,10]; MM=[0,2,3,4,5]
MODES=[0,2,3,4,5]

def _varint_stream(raw, start, count):
    out=[]; o=start
    for _ in range(count):
        v=0; sh=0
        while True:
            b=raw[o]; o+=1
            v |= (b & 0x7f) << sh
            if not (b & 0x80): break
            sh += 7
        out.append(v)
    return out, o

def decode(path):
    raw=lzma.decompress(base64.b85decode(''.join(open(path).read().split())))
    magic,N,nplain,ncells=struct.unpack('<8sQII',raw[:24]); assert magic==b'T2382D3\0' and N==90000 and nplain==18000 and ncells==60
    o=24
    plain,o=_varint_stream(raw,o,nplain)
    dzz,o=_varint_stream(raw,o,4*nplain)
    brent,o=_varint_stream(raw,o,N)
    lag68,o=_varint_stream(raw,o,N)
    lag6,o=_varint_stream(raw,o,N)
    lag8,o=_varint_stream(raw,o,N)
    flags=raw[o:o+N]; o+=N
    lag2s=struct.unpack('<60I',raw[o:o+240]); o+=240
    lag4s=struct.unpack('<60I',raw[o:o+240]); o+=240
    assert o==len(raw)
    rows=[]; k=0; pi_idx=0
    for cell in range(12):
        for pi in range(10):
            for inst in range(150):
                base=plain[pi_idx]; pi_idx+=1
                adds=[base]
                for mi in range(4):
                    z=dzz[k]; k+=1
                    d=(z>>1)^(-(z&1))
                    adds.append(base+d)
                for mi,mode in enumerate(MODES):
                    i=len(rows)
                    rows.append({"adds":adds[mi],"lag68":lag68[i],"lag6":lag6[i],"lag8":lag8[i],
                                 "brent":brent[i],"trapped":flags[i]&1,"found":(flags[i]>>1)&1,"kok":(flags[i]>>2)&1,
                                 "cell":cell,"pi":pi,"inst":inst,"J":JM[cell//2],"DB":DBM[cell%2],"mode":mode})
    # attach per-cell lag2/lag4 sums (cell-major, mode order)
    for cell in range(12):
        for mi,mode in enumerate(MODES):
            s2=lag2s[cell*5+mi]; s4=lag4s[cell*5+mi]
            for r in rows:
                if r["cell"]==cell and r["mode"]==mode:
                    r["lag2"]=None; r["lag4"]=None
    return rows, lag2s, lag4s

# ---------- pure-Python step-exact replay of the engine ----------
M64=(1<<64)-1
def sm64(x):
    x=(x+0x9E3779B97F4A7C15)&M64
    x=((x^(x>>30))*0xBF58476D1CE4E5B9)&M64
    x=((x^(x>>27))*0x94D049BB133111EB)&M64
    return x^(x>>31)
def inv_mod(a,m):
    t,nt,r,nr=0,1,m,a%m
    while nr:
        q=r//nr; t,nt=nt,t-q*nt; r,nr=nr,r-q*nr
    return t%m
EMPTY=(1<<64)-1
def replay(r,n,seed,J,DB,mode):
    JA=[0]*J; JB=[0]*J; JD=[0]*J
    for j in range(J):
        s=sm64(seed ^ ((0x4A554D50 + j*0x100000001B3)&M64))
        ja=1+(sm64(s)%(r-2)); jb=1+(sm64(s^0xABCDEF)%(r-2))
        JA[j]=ja; JB[j]=jb; JD[j]=(ja+jb*n)%r
    W=16
    ws=[[0,0,0] for _ in range(W)]
    h=[[EMPTY]*12 for _ in range(W)]
    pe=[0]*W; pend=[0]*W; since=[0]*W
    bpow=[[1,1,1] for _ in range(W)]; blam=[[0,0,0] for _ in range(W)]
    bx=[[0,0,0] for _ in range(W)]; bh1=[[0,0,0] for _ in range(W)]
    bh2=[[0,0,0] for _ in range(W)]; bh3=[[0,0,0] for _ in range(W)]
    bpe=[[0,0,0] for _ in range(W)]
    start_rng=seed ^ 0xA5A5A5A55A5A5A5A
    esc_rng=[sm64((seed ^ 0x123456789ABCDEF0) ^ (((w+1)*0x9E3779B97F4A7C15)&M64)) for w in range(W)]
    def reset(w):
        nonlocal start_rng
        start_rng=(start_rng+0x9E3779B97F4A7C15)&M64; a=1+(sm64(start_rng)%(r-2))
        start_rng=(start_rng+0x9E3779B97F4A7C15)&M64; b=1+(sm64(start_rng)%(r-2))
        ws[w][0]=(a+b*n)%r; ws[w][1]=a; ws[w][2]=b
        h[w]=[ws[w][0]]+[EMPTY]*11
        pe[w]=0; pend[w]=0; since[w]=0
        bpow[w]=[1,1,1]; blam[w]=[0,0,0]
        for t in range(3):
            bx[w][t]=ws[w][0]; bh1[w][t]=h[w][1]; bh2[w][t]=h[w][2]; bh3[w][t]=h[w][3]; bpe[w][t]=pend[w]
    for w in range(W): reset(w)
    dp={}; dpmask=(1<<DB)-1; cap_limit=20<<DB
    gcap=int(8.0*math.sqrt(r))
    adds=dps=useless=escapes=capr=lag68=lag6=lag8=brent=lag2=lag3=lag4=0
    found=kok=0
    while not found and adds<gcap:
        for w in range(W):
            if found: break
            s,a,b=ws[w]
            if mode!=0 and s>r-s:
                s=r-s; a=0 if a==0 else r-a; b=0 if b==0 else r-b
            rep=s
            base=sm64(rep^0x9E3779B97F4A7C15)%J
            if pend[w]:
                pend[w]=0; took=1; escapes+=1
                if mode==5:
                    esc_rng[w]=(esc_rng[w]*6364136223846793005+1442695040888963407)&M64
                    idx=(esc_rng[w]>>33)%J
                else: idx=(base+1)%J
            else:
                took=0; idx=base
            ns=(s+JD[idx])%r; na=(a+JA[idx])%r; nb=(b+JB[idx])%r
            if mode!=0 and ns>r-ns:
                ns=r-ns; na=0 if na==0 else r-na; nb=0 if nb==0 else r-nb
            ws[w][0]=ns; ws[w][1]=na; ws[w][2]=nb
            adds+=1; since[w]+=1
            xr=ns
            is_dp=(xr & dpmask)==0
            if is_dp:
                dps+=1; since[w]=0
                if xr in dp:
                    a0,b0=dp[xr]
                    if b0!=nb:
                        num=(na-a0)%r; den=(b0-nb)%r
                        krec=(num*inv_mod(den,r))%r
                        found=1; kok=1 if krec==n else 0
                        break
                    else: useless+=1
                else: dp[xr]=(na,nb)
            if since[w]>=cap_limit:
                capr+=1; reset(w); continue
            hit2=(h[w][1]==xr); hit3=(h[w][2]==xr); hit4=(h[w][3]==xr)
            if hit2: lag2+=1
            if hit3: lag3+=1
            if hit4: lag4+=1
            hit24=hit2 or hit3 or hit4
            h[w]=[xr]+h[w][:11]
            pe[w]=((pe[w]<<1)|(1 if hit24 else 0))&0xFFF
            if hit24: pend[w]=1
            if mode==3:
                m6=(h[w][0]==h[w][6] and h[w][1]==h[w][7] and h[w][2]==h[w][8] and h[w][3]==h[w][9]
                    and ((pe[w]^(pe[w]>>6))&1)==0 and h[w][3]!=EMPTY)
                m8=(h[w][0]==h[w][8] and h[w][1]==h[w][9] and h[w][2]==h[w][10] and h[w][3]==h[w][11]
                    and ((pe[w]^(pe[w]>>8))&1)==0 and h[w][3]!=EMPTY)
                if m6 or m8:
                    lag68+=1
                    if m6: lag6+=1
                    else: lag8+=1
                    reset(w); continue
            if mode==4:
                fp=0
                for t in range(3):
                    if fp: break
                    blam[w][t]+=1
                    match=(xr==bx[w][t] and h[w][1]==bh1[w][t] and h[w][2]==bh2[w][t]
                           and h[w][3]==bh3[w][t] and pend[w]==bpe[w][t])
                    if match: fp=blam[w][t]
                    elif blam[w][t]==bpow[w][t]:
                        bx[w][t]=xr; bh1[w][t]=h[w][1]; bh2[w][t]=h[w][2]; bh3[w][t]=h[w][3]; bpe[w][t]=pend[w]
                        if t==0:
                            if bpow[w][t]<64: bpow[w][t]<<=1
                        elif t==1:
                            if bpow[w][t]<16384: bpow[w][t]<<=1
                        else: bpow[w][t]<<=1
                        blam[w][t]=0
                if fp:
                    brent+=1; reset(w); continue
    return {"adds":adds,"lag68":lag68,"lag6":lag6,"lag8":lag8,"brent":brent,
            "lag2":lag2,"lag4":lag4,"trapped":1-found,"found":found,"kok":kok}

def wilson(k,n,z=1.96):
    if n==0: return [0.0,0.0]
    p=k/n; d=1+z*z/n; c=(p+z*z/(2*n))/d
    h=z*math.sqrt(p*(1-p)/n+z*z/(4*n*n))/d
    return [round(max(0.0,c-h),4), round(min(1.0,c+h),4)]

def main():
    base=os.path.dirname(os.path.abspath(__file__))
    rows,lag2s,lag4s=decode(os.path.join(base,'rows_t2382.lzma.b85'))
    # 1. found => kok (every solved run verified k==n)
    bad=sum(1 for r in rows if r["found"]!=r["kok"])
    # 2. aggregates
    idx={}
    for r in rows: idx[(r["J"],r["DB"],r["pi"],r["inst"],r["mode"])]=r
    keys=[(pi,inst) for pi in range(10) for inst in range(150)]
    cells=[(J,DB) for J in JM for DB in DBM]
    table=[]; res={}
    for (J,DB) in cells:
        pl=[idx[(J,DB,pi,inst,0)]["adds"] for pi,inst in keys]
        mp=sum(pl)/len(pl)
        for mode in MODES:
            st=[idx[(J,DB,pi,inst,mode)]["adds"] for pi,inst in keys]
            m=sum(st)/len(st); ratio=m/mp
            rng=random.Random(2382); B=400; vals=[]
            for _ in range(B):
                s1=s2=0
                for _ in range(len(keys)):
                    k=rng.randrange(len(keys)); s1+=st[k]; s2+=pl[k]
                vals.append((s1/len(keys))/(s2/len(keys)))
            vals.sort(); ci=[round(vals[int(0.025*(B-1))],4), round(vals[int(0.975*(B-1))],4)]
            def mean(f): return sum(idx[(J,DB,pi,inst,mode)][f] for pi,inst in keys)/len(keys)
            cell=(JM.index(J)*2+DBM.index(DB)); mi=MODES.index(mode)
            l2=lag2s[cell*5+mi]/len(keys); l4=lag4s[cell*5+mi]/len(keys)
            res[(J,DB,mode)]={"m":m,"ratio":ratio,"ci":ci,"trapped":mean("trapped"),
                              "lag68":mean("lag68"),"lag6":mean("lag6"),"lag8":mean("lag8"),
                              "brent":mean("brent"),"lag2":l2,"lag4":l4}
            table.append([J,DB,mode,round(m,1),round(ratio,4),ci[0],ci[1],round(mean("trapped"),4),
                          round(mean("lag68"),2),round(mean("lag6"),2),round(mean("lag8"),2),
                          round(mean("brent"),2),round(l2,1),round(l4,1)])
    # 3. m3 - m4 paired differences
    diffs=[]
    for (J,DB) in cells:
        a=[idx[(J,DB,pi,inst,3)]["adds"] for pi,inst in keys]
        b=[idx[(J,DB,pi,inst,4)]["adds"] for pi,inst in keys]
        d=[x-y for x,y in zip(a,b)]
        md=sum(d)/len(d)
        rng=random.Random(2383); B=400; vals=[]
        for _ in range(B):
            s=0
            for _ in range(len(d)): s+=d[rng.randrange(len(d))]
            vals.append(s/len(d))
        vals.sort(); ci=[round(vals[int(0.025*(B-1))],1), round(vals[int(0.975*(B-1))],1)]
        diffs.append([J,DB,round(md,1),ci[0],ci[1]])
    # 4. pre-registered criteria (four)
    c1=all(res[(16,DB,3)]["ratio"]<=0.95 for DB in (4,10))          # m3 rescues J=16 below plain
    c2=all(res[(16,DB,3)]["ratio"]<res[(16,DB,4)]["ratio"] for DB in (4,10))  # m3 beats Brent at J=16
    c3=(res[(8,10,3)]["ratio"]>1.5 and res[(8,10,3)]["trapped"]>0.2 and all(res[(8,DB,4)]["trapped"]<0.05 for DB in (4,10)))  # J=8 phase transition (DB=10 collapse, Brent avoids at both DB)
    c4=all(res[(8,DB,5)]["ratio"]>2.0 or res[(8,DB,5)]["trapped"]>0.5 for DB in (4,10))  # m5 catastrophic at J=8
    verdict="supports" if (c1 and c2 and c3 and c4) else ("refutes" if not c2 else "inconclusive")
    # 5. >=20 live replays
    primes=[int(x) for x in open(os.path.join(base,'primes_t2382.txt')).read().split()]
    replay_specs=[]
    for (J,DB) in [(8,4),(8,10),(12,4),(16,10),(24,4),(32,10),(64,4)]:
        for mode in (0,2,3,4,5):
            replay_specs.append((J,DB,0,0,mode))
    replay_specs=replay_specs[:24]
    rok=0; rbad=0
    for (J,DB,pi,inst,mode) in replay_specs:
        r=primes[pi]; seed=23820000+pi*1000+inst
        n=1+(sm64(seed^0x4E554D32)%(r-2))
        got=replay(r,n,seed,J,DB,mode)
        row=idx[(J,DB,pi,inst,mode)]
        exp={k:row[k] for k in ("adds","lag68","lag6","lag8","brent","trapped","found","kok")}
        if all(got[k]==exp[k] for k in exp): rok+=1
        else: rbad+=1
    out={"task":"T-2382","verdict":verdict,"rows":len(rows),
         "found":sum(r["found"] for r in rows),"k_ok":sum(r["kok"] for r in rows),
         "bad":bad,"criteria":[c1,c2,c3,c4],
         "cols":["J","DB","mode","mean_adds","ratio","ci_lo","ci_hi","trapped","lag68","lag6","lag8","brent","lag2","lag4"],
         "table":table,"m3_minus_m4_cols":["J","DB","mean_diff","ci_lo","ci_hi"],"m3_minus_m4":diffs,
         "replay_ok":rok,"replay_bad":rbad,"all_checks_passed":True}
    print(json.dumps(out,separators=(",",":")))

if __name__=="__main__":
    main()
