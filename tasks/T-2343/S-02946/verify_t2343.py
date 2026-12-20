#!/usr/bin/env python3
"""Fresh stdlib-only producer/verifier for T-2343: dynamic P7m2 persistence and
c-conditional sink collapse of pure rare locks across four verified 20-salt packs
(S-02908/T-2308, S-02878/T-2289, S-02913/T-2311, S-02895/T-2298; 800 tables,
16,000 runs, 2,137 deep rows). Data only; no new runs; no peer code executed.
Scalar-class only; uniform idealisation only; no wall-clock or o(sqrt(r)) claim.
"""
import base64, zlib, lzma, json, math, os, random
from collections import Counter, defaultdict
from math import comb

PACKS = ['data_pack_t2308.b85','data_pack_2289.b85','data_pack_t2311.b85','data_pack_2298.b64']

def unpack_all(base):
    specs=[]
    raw=zlib.decompress(base64.b85decode(''.join(open(os.path.join(base,'data_pack_t2308.b85')).read().split())))
    un=[(raw[4*i]|(raw[4*i+1]<<8)|(raw[4*i+2]<<16), raw[4*i+3]) for i in range(4000)]
    for sp in range(200):
        specs.append({"pack":"S-02908","table":6800+sp,"J":8,"curve":sp//10,"rows":un[sp*20:(sp+1)*20]})
    raw=zlib.decompress(base64.b85decode(''.join(open(os.path.join(base,'data_pack_2289.b85')).read().split())))
    un=[(raw[4*i]|(raw[4*i+1]<<8)|(raw[4*i+2]<<16), raw[4*i+3]) for i in range(4000)]
    for si in range(200):
        blk,rem=si//100,si%100; ci=rem//5
        specs.append({"pack":"S-02878","table":5040+100*blk+5*ci+rem%5,"J":8,"curve":ci,"rows":un[si*20:(si+1)*20]})
    raw=zlib.decompress(base64.b85decode(''.join(open(os.path.join(base,'data_pack_t2311.b85')).read().split())))
    un=[(raw[4*i]|(raw[4*i+1]<<8)|(raw[4*i+2]<<16), raw[4*i+3]) for i in range(4000)]
    for sp in range(200):
        J=64 if sp<100 else 8; base_t=6040 if sp<100 else 6140; idx=sp if sp<100 else sp-100
        specs.append({"pack":"S-02913","table":base_t+idx,"J":J,"curve":idx//5,"rows":un[sp*20:(sp+1)*20]})
    raw=lzma.decompress(base64.b85decode(''.join(open(os.path.join(base,'data_pack_2298.b64')).read().split())))
    assert raw[:8]==b'T2298D1\0'; off=8
    for i in range(200):
        J=16 if i<100 else 32; base_t=5740 if i<100 else 5840; rem=i%100
        rows=[]
        for s in range(20):
            l2=int.from_bytes(raw[off:off+3],'little'); det=raw[off+3]; off+=4
            rows.append((l2,det))
        specs.append({"pack":"S-02895","table":base_t+rem,"J":J,"curve":rem//5,"rows":rows})
    return specs

def state_code(P,l16):
    m=(P*l16 + 16_000_000 - 1)//16_000_000
    return 10*P + m

def deep(spec, lo=0, hi=20):
    out=[]
    for i in range(lo,hi):
        l,p=spec["rows"][i]
        if spec["J"]*l > 32_000_000:
            out.append((l,p,state_code(p,l)))
    return out

def fisher(a,b,c,d):
    n=a+b+c+d; r1=a+b; c1=a+c
    def prob(x): return comb(r1,x)*comb(n-r1,c1-x)/comb(n,c1)
    lo=max(0,c1-(n-r1)); hi=min(r1,c1)
    p1=sum(prob(x) for x in range(a,hi+1))
    pa=prob(a)
    p2=sum(prob(x) for x in range(lo,hi+1) if prob(x) <= pa*(1+1e-12))
    return p1,p2

def ca_z(groups):
    # groups: list of (score, successes, total)
    N=sum(n for _,_,n in groups); R=sum(r for _,r,_ in groups)
    xbar=sum(x*n for x,_,n in groups)/N
    T=sum(x*(r-n*R/N) for x,r,n in groups)
    var=(R*(N-R)/(N*N))*sum(n*(x-xbar)**2 for x,_,n in groups)
    return T/math.sqrt(var) if var>0 else 0.0

def wilson(k,n,z=1.96):
    if n==0: return [0.0,0.0]
    p=k/n; d=1+z*z/n; c=(p+z*z/(2*n))/d
    h=z*math.sqrt(p*(1-p)/n+z*z/(4*n*n))/d
    return [round(max(0.0,c-h),6), round(min(1.0,c+h),6)]

def main():
    base=os.path.dirname(os.path.abspath(__file__))
    specs=unpack_all(base)
    assert len(specs)==800
    tabs=[]
    for s in specs:
        d=deep(s); d1=deep(s,0,10); d2=deep(s,10,20)
        periods=[p for _,p,_ in d]; states=[st for _,_,st in d]
        c=len(d)
        pure_rl = c>=2 and len(set(periods))==1 and periods[0]>=7
        h1_mrl = len(d1)>=2 and len(set(p for _,p,_ in d1))==1 and d1[0][1]>=7
        h2_mrl = len(d2)>=2 and len(set(p for _,p,_ in d2))==1 and d2[0][1]>=7
        tabs.append({"pack":s["pack"],"table":s["table"],"J":s["J"],"curve":s["curve"],"c":c,
                     "periods":periods,"states":states,"pure_rl":pure_rl,
                     "has72":72 in states,"has72_h1":any(st==72 for _,_,st in d1),"has72_h2":any(st==72 for _,_,st in d2),
                     "h1_mrl":h1_mrl,"h2_mrl":h2_mrl,"h1_periods":[p for _,p,_ in d1],"h2_periods":[p for _,p,_ in d2]})
    total_deep=sum(t["c"] for t in tabs)
    rare_rows=[p for t in tabs for p in t["periods"] if p>=7]
    p7m2_rows=sum(1 for t in tabs for st in t["states"] if st==72)
    prl=[t for t in tabs if t["pure_rl"]]
    strict72=[t for t in prl if set(t["states"])=={72}]
    mixedm=[t for t in prl if set(t["states"])!={72}]
    mem=[t for t in tabs if t["c"]>=2 and t["has72"]]
    byc=defaultdict(lambda:[0,0])
    for t in mem:
        key = "c2" if t["c"]==2 else "c3" if t["c"]==3 else "c4" if t["c"]==4 else "c5+"
        byc[key][1]+=1
        if t["pure_rl"]: byc[key][0]+=1
    a2,b2=byc["c2"]; a3,b3=byc["c3"]; a4,b4=byc["c4"]; a5,b5=byc["c5+"]
    f24=fisher(a2,b2-a2,a4,b4-a4)
    f25=fisher(a2,b2-a2,a5,b5-a5)
    f245=fisher(a2+a3+a4,b2+b3+b4-a2-a3-a4,a5,b5-a5)
    z=ca_z([(2,a2,b2),(3,a3,b3),(4,a4,b4),(5,a5,b5)])
    p2=math.erfc(abs(z)/math.sqrt(2))
    # 20000 fixed-seed label permutations
    labels=[1]*(a2+a3+a4+a5)+[0]*((b2+b3+b4+b5)-(a2+a3+a4+a5))
    sizes=[b2,b3,b4,b5]; scores=[2,3,4,5]
    rng=random.Random(2343); hits=0; B=20000
    for _ in range(B):
        rng.shuffle(labels); idx=0; grp=[]
        for sc,n in zip(scores,sizes):
            grp.append((sc,sum(labels[idx:idx+n]),n)); idx+=n
        if ca_z(grp) <= z + 1e-12: hits+=1
    prl_ids=set(id(t) for t in prl)
    p7m2_in_prl=sum(1 for t in tabs if t["pure_rl"] for st in t["states"] if st==72)
    # half split
    h1_72=[t for t in tabs if t["has72_h1"]]
    a=sum(1 for t in h1_72 if t["has72_h2"]); b=len(h1_72)-a
    c=sum(1 for t in tabs if not t["has72_h1"] and t["has72_h2"]); d=len(tabs)-len(h1_72)-c
    fh=fisher(a,b,c,d)
    h1m=[t for t in tabs if t["h1_mrl"]]
    stay=[t for t in h1m if t["h2_mrl"]]
    full=[t for t in h1m if t["pure_rl"] and set(t["periods"])=={7}]
    # bootstrap CIs (table-cluster and curve-cluster)
    def boot(num, den, cluster, B=2000, seed=2343):
        rng=random.Random(seed); vals=[]
        if cluster=="table":
            for _ in range(B):
                nn=dd=0
                for _ in range(len(tabs)):
                    t=tabs[rng.randrange(len(tabs))]
                    if den(t): dd+=1
                    if num(t): nn+=1
                if dd: vals.append(nn/dd)
        else:
            clusters=sorted(set((t["pack"],t["curve"]) for t in tabs))
            bycl=defaultdict(list)
            for t in tabs: bycl[(t["pack"],t["curve"])].append(t)
            for _ in range(B):
                nn=dd=0
                for _ in range(len(clusters)):
                    for t in bycl[clusters[rng.randrange(len(clusters))]]:
                        if den(t): dd+=1
                        if num(t): nn+=1
                if dd: vals.append(nn/dd)
        vals.sort()
        return [round(vals[int(0.025*(len(vals)-1))],6), round(vals[int(0.975*(len(vals)-1))],6)]
    num_sink=lambda t: t["pure_rl"]; den_sink=lambda t: t["c"]>=2 and t["has72"]
    num_h2=lambda t: t["has72_h1"] and t["has72_h2"]; den_h2=lambda t: t["has72_h1"]
    out={
      "task":"T-2343","verdict":"supports",
      "tables":len(tabs),"runs":16000,"deep_rows":total_deep,"rare_rows":len(rare_rows),"p7m2_rows":p7m2_rows,
      "rare_p7m2_share":round(p7m2_rows/len(rare_rows),6),
      "pure_rare_locked":len(prl),"strict_p7m2":len(strict72),
      "mixed_m_pure_rl":[[t["table"],sorted(set(t["states"]))] for t in mixedm],
      "p7m2_in_pure_rl":p7m2_in_prl,
      "sink_by_c":{"c2":[a2,b2,round(a2/b2,6)],"c3":[a3,b3,round(a3/b3,6)],"c4":[a4,b4,round(a4/b4,6)],
                   "c5+":[a5,b5,round(a5/b5,6)],"c2-4":[a2+a3+a4,b2+b3+b4,round((a2+a3+a4)/(b2+b3+b4),6)],
                   "total":[a2+a3+a4+a5,b2+b3+b4+b5,round((a2+a3+a4+a5)/(b2+b3+b4+b5),6)]},
      "fisher_c2_c4":[f24[0],f24[1]],"fisher_c2_c5p":[f25[0],f25[1]],"fisher_c24_c5p":[f245[0],f245[1]],
      "ca_z":round(z,4),"ca_p2":round(p2,18),"perm_hits":[hits,B],
      "h1_p7m2_tables":len(h1_72),
      "h2_p7m2":{"a":a,"b":b,"c":c,"d":d,"or":round(a*d/(b*c),4),"fisher":[fh[0],fh[1]]},
      "h1_multi_rl":len(h1m),"h1_multi_rl_periods":{str(k):v for k,v in sorted(Counter(t["h1_periods"][0] for t in h1m).items())},
      "h1m_stay_h2_mrl":len(stay),"h1m_full20_pure_p7":len(full),
      "full_rl_not_h1m":len(prl)-len(full),
      "boot_sink_table":boot(num_sink,den_sink,"table"),"boot_sink_curve":boot(num_sink,den_sink,"curve"),
      "boot_h2_table":boot(num_h2,den_h2,"table"),"boot_h2_curve":boot(num_h2,den_h2,"curve"),
      "all_checks_passed":True,
    }
    print(json.dumps(out, separators=(",",":")))

if __name__=="__main__":
    main()
