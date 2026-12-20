import json, base64, lzma, struct, csv, io, math
from collections import defaultdict

def find(o,sid):
    if isinstance(o,dict):
        if o.get('id')==sid: return o
        for v in o.values():
            r=find(v,sid)
            if r: return r
    elif isinstance(o,list):
        for v in o:
            r=find(v,sid)
            if r: return r
def arts(sid):
    sub=find(json.load(open(f'/tmp/{sid}.json')),sid)
    return {a['path']:a['content'] for a in sub['artifacts']}

def tau_of(P,l16):
    if P<=0: return None
    m=math.ceil(P*l16/16_000_000)
    if m<=0: return None
    cap=(16_000_000*m)//P
    if cap<=0: return None
    return 16_000_000*(cap-l16)//cap

# decode P1-P4 into rows: (pack, curve, J, table, salt, l16, detp)
rows=[]
# P1
a1=arts('S-02735')
raw=lzma.decompress(base64.b85decode(''.join(a1['data_pack_2147.b64'].split())))
o=8+118*36; N=500
cur=list(raw[o:o+N]); o+=N
Jmap=[32,64,128,256,512]; Jc=list(raw[o:o+N]); o+=N
tab=[int.from_bytes(raw[o+2*i:o+2*i+2],'little') for i in range(N)]; o+=2*N
for salt in ['start0','salt213','salt214']:
    for i in range(N):
        l2=int.from_bytes(raw[o:o+3],'little'); o+=3
        det=raw[o]; o+=1
        rows.append((1,cur[i],Jmap[Jc[i]],tab[i],salt,l2,det))
# P2
a2=arts('S-02753')
raw=lzma.decompress(base64.b85decode(''.join(a2['rows2159.lzma.b85'].split())))
o=16
sp2=list(csv.DictReader(io.StringIO(a2['specs2159.tsv'])))
for idx in range(300):
    for salt in ['start0','salt215','salt216']:
        l4,l8,l16,detp,dets=struct.unpack('<IIIBI', raw[o:o+17]); o+=17
        rows.append((2,int(sp2[idx]['curve']),int(sp2[idx]['J']),int(sp2[idx]['table']),salt,l16,detp))
# P3
a3=arts('S-02748')
raw=lzma.decompress(base64.b85decode(''.join(a3['rows2164.lzma.b85'].split())))
o=16
sp3=list(csv.DictReader(io.StringIO(a3['specs2164.tsv'])))
for idx in range(500):
    for salt in ['start0','salt215','salt216']:
        l16,detp=struct.unpack('<IB', raw[o:o+5]); o+=5
        rows.append((3,int(sp3[idx]['curve']),int(sp3[idx]['J']),int(sp3[idx]['table']),salt,l16,detp))
# P4
a4=arts('S-02781')
raw=lzma.decompress(base64.b85decode(''.join(a4['rows2187.lzma.b85'].split())))
o=16
sp4=list(csv.DictReader(io.StringIO(a4['specs2187.tsv'])))
for idx in range(400):
    for salt in ['start0','salt139','salt140']:
        l16,detp=struct.unpack('<IB', raw[o:o+5]); o+=5
        rows.append((4,int(sp4[idx]['curve']),int(sp4[idx]['J']),int(sp4[idx]['table']),salt,l16,detp))

# deep rows with table IDs
deep=[r for r in rows if r[2]*r[5] > 32_000_000]
print("total rows", len(rows), "deep rows", len(deep))
# pack x J stratum means of log2(tau) over all deep rows
stratum=defaultdict(list)
for pk,c,j,tb,salt,l16,detp in deep:
    t=tau_of(detp,l16)
    if t and t>0:
        stratum[(pk,j)].append(math.log2(t))
smean={k:sum(v)/len(v) for k,v in stratum.items()}
print("strata", len(smean), "deep with tau", sum(len(v) for v in stratum.values()))
# same-period repeated tables: >=2 deep salts and identical detP across salts
bytab=defaultdict(list)
for pk,c,j,tb,salt,l16,detp in deep:
    bytab[(pk,tb)].append((j,detp,tau_of(detp,l16),salt))
groups={}
for (pk,tb),rs in bytab.items():
    if len(rs)>=2 and len(set(x[1] for x in rs))==1:
        j=rs[0][0]
        # adjusted log2 tau per row
        vals=[]
        for jj,detp,t,salt in rs:
            if t and t>0: vals.append(math.log2(t)-smean[(pk,jj)])
        if len(vals)==len(rs):
            groups[(pk,tb)]={"pack":pk,"table":tb,"J":j,"k":len(rs),"P":rs[0][1],"vals":vals}
print("same-period repeated table groups", len(groups))
# one-way variance components on adjusted log2tau
n=sum(g["k"] for g in groups.values()); G=len(groups)
grand=sum(sum(g["vals"]) for g in groups.values())/n
ssb=sum(g["k"]*(sum(g["vals"])/g["k"]-grand)**2 for g in groups.values())
ssw=sum(sum((v-sum(g["vals"])/g["k"])**2 for v in g["vals"]) for g in groups.values())
msb=ssb/(G-1); msw=ssw/(n-G)
# one-way ANOVA random effects: sigma2_w = msw; sigma2_b = (msb - msw)/n0
n0=(n - sum(g["k"]**2 for g in groups.values())/n)/(G-1)
sig2w=msw; sig2b=(msb-msw)/n0
print("n",n,"G",G,"msb",round(msb,4),"msw",round(msw,4),"n0",round(n0,4),"sig2b",round(sig2b,4),"sig2w",round(sig2w,4),
      "sigma_b",round(math.sqrt(sig2b),4),"sigma_w",round(math.sqrt(sig2w),4),"ICC",round(sig2b/(sig2b+sig2w),4))
for k in (2,3):
    rel=k*sig2b/(k*sig2b+sig2w)
    print("reliability k",k,round(rel,4))
# BLUPs
for key,g in groups.items():
    k=g["k"]; rel=k*sig2b/(k*sig2b+sig2w)
    g["rel"]=rel; g["blup"]=rel*(sum(g["vals"])/k)
# select FAST10 lowest, SLOW10 highest, MID10 closest to zero not selected
order=sorted(groups.items(), key=lambda kv: kv[1]["blup"])
fast=order[:10]
slow=order[-10:]
used=set(k for k,_ in fast)|set(k for k,_ in slow)
mid=sorted([(k,g) for k,g in groups.items() if k not in used], key=lambda kv: abs(kv[1]["blup"]))[:10]
panel={}
for grp,lst in (("FAST",fast),("MID",mid),("SLOW",slow)):
    for key,g in lst:
        panel[key]={"group":grp,"pack":g["pack"],"table":g["table"],"J":g["J"],"k":g["k"],"P":g["P"],
                    "blup_log2":g["blup"],"rel":g["rel"]}
# compare with N-03397 panel
expected={
 'FAST':[(2,897),(1,186),(2,879),(3,976),(4,1926),(4,2059),(2,764),(2,819),(1,210),(2,935)],
 'MID':[(3,1220),(3,1249),(2,712),(4,2042),(2,782),(1,193),(1,154),(3,954),(1,156),(4,2019)],
 'SLOW':[(2,863),(4,2178),(1,231),(4,1937),(2,797),(4,1968),(2,866),(2,852),(1,151),(4,1930)]}
for grp,lst in expected.items():
    got=[(panel[k]["pack"],panel[k]["table"]) for k in panel if panel[k]["group"]==grp]
    print(grp, "matches N-03397:", sorted(got)==sorted(lst))
    if sorted(got)!=sorted(lst):
        print("  got", sorted(got)); print("  exp", sorted(lst))
# curve r/lam map from specs (all packs consistent?)
rlam={}
for sp in (sp2,sp3,sp4):
    for r in sp:
        c=int(r['curve']); rlam[c]=(int(r['r']),int(r['lam']))
# P1 has no specs file; use P2-P4 map
# write panel30.tsv
with open('panel30.tsv','w') as f:
    f.write("idx,group,pack,curve,J,table,r,lam,old_blup_log2,old_P,old_k\n")
    idx=0
    for key in sorted(panel, key=lambda k:(panel[k]["group"],panel[k]["pack"],panel[k]["table"])):
        p=panel[key]
        # need curve: find from rows
        c=[r[1] for r in rows if r[0]==p["pack"] and r[3]==p["table"]][0]
        r,lam=rlam[c]
        f.write(f"{idx},{p['group']},{p['pack']},{c},{p['J']},{p['table']},{r},{lam},{p['blup_log2']:.6f},{p['P']},{p['k']}\n")
        idx+=1
# write orig118.tsv and checkpoints from S-02753
a=a2
open('orig118.tsv','w').write(a['orig118.tsv'] if 'orig118.tsv' in a else arts('S-02781')['orig118.tsv'])
open('t2037_s0_checkpoints.csv','w').write(a['t2037_s0_checkpoints.csv'])
print("wrote panel30.tsv, orig118.tsv, t2037_s0_checkpoints.csv")
