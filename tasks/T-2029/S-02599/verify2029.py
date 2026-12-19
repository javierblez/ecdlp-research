#!/usr/bin/env python3
# T-2029 verifier (stdlib): recomputes confusion matrices and period histograms
# from shipped rows2029.csv, checks 4M checkpoint against S-02589 shipped rows,
# and re-simulates 3 sample trajectories to 200k additions in pure Python
# (fresh implementation of the scalar-class G6 spec) against shipped checkpoints.
import csv, json, collections, os
HERE = os.path.dirname(os.path.abspath(__file__))
rows = list(csv.DictReader(open(os.path.join(HERE, "rows2029.csv"))))
for r in rows:
    for k in r:
        if k != "label":
            r[k] = float(r[k]) if "." in r[k] else int(r[k])

M1=0x9e3779b97f4a7c15; M2=0xd1b54a32d192ed03; M3=0x94d049bb133111eb
M4=0xbf58476d1ce4e5b9; M5=0xdb4f0b9175ae2165; M6=0xa0761d6478bd642f
MASK=(1<<64)-1
def mix64(z):
    z=(z+M1)&MASK; z=((z^(z>>30))*M4)&MASK; z=((z^(z>>27))*M3)&MASK
    return z^(z>>31)
def rotl(x,k): return ((x<<k)|(x>>(64-k)))&MASK
CURVES=json.load(open(os.path.join(HERE,"curves2029.json")))
def resim(curve,J,table,steps=200000):
    r=CURVES[curve]["r"]; lam=CURVES[curve]["lambda"]; lam2=lam*lam%r
    def canon(s):
        a=s*lam%r; b=s*lam2%r
        return min(s if s else 0, r-s if s else 0, a if a else 0, r-a if a else 0,
                   b if b else 0, r-b if b else 0)
    base=(19562026 ^ ((curve+1)*M1&MASK) ^ (J*M2&MASK) ^ ((table+1)*M3&MASK))&MASK
    ca=mix64(base^0x63615f73656564); cb=mix64(rotl(base,23)^0x63625f73656564)
    offs=[]
    for j in range(J):
        v=(mix64(ca^((j+1)*M5&MASK))^mix64(cb^((j+1)*M6&MASK)))%r
        offs.append(v if v else 1)
    s=canon(1+(mix64(ca^rotl(cb,17)^0x5354415254)%(r-1)))
    hist=[]; last=0; lag2=0; esc=0
    for _ in range(steps):
        found=0
        for l in range(2,min(len(hist),12)+1):
            if hist[l-1]==s: found=l; break
        if found:
            idx=(last+1)&(J-1); esc+=1
            if found==2: lag2+=1
        else:
            idx=mix64(s)&(J-1)
        nxt=canon((s+offs[idx])%r)
        hist=[s] if found else ([s]+hist)[:12]
        last=idx; s=nxt
    return lag2,esc

def confusion(detkey):
    out={}
    for label in ("deep","mild","clean"):
        sub=[r for r in rows if r["label"]==label]
        det=sum(1 for r in sub if r[detkey]>0)
        out[label]={"n":len(sub),"detected":det,"rate":round(det/len(sub),4) if sub else None}
    # mild persistent subset: a16 in [0.5,5)
    pers=[r for r in rows if r["label"]=="mild" and 0.5<=r["a16"]<5]
    det=sum(1 for r in pers if r[detkey]>0)
    out["mild_persistent"]={"n":len(pers),"detected":det,
        "rate":round(det/len(pers),4) if pers else None}
    return out

def main():
    assert len(rows)==152, len(rows)
    mismatch=sum(1 for r in rows if r["lag2_4m"]!=r["lag2_4m_shipped"] or r["esc_4m"]!=r["esc_4m_shipped"])
    samples=[rows[0],rows[59],rows[93]]
    resim_ok=True
    for r in samples:
        lag2,esc=resim(int(r["curve"]),int(r["J"]),int(r["table"]))
        if lag2!=r["lag2_200k"] or esc!=r["esc_200k"]: resim_ok=False
    hist1364=collections.Counter(int(r["detP_13_64"]) for r in rows if r["detP_13_64"]>0)
    hist12=collections.Counter(int(r["detP_le12"]) for r in rows if r["detP_le12"]>0)
    mild=[r for r in rows if r["label"]=="mild"]
    out={"ok":True,"task":"T-2029","rows":len(rows),
      "checkpoint_4m_mismatch":mismatch,"resim_200k_ok":resim_ok,
      "mild_a16_classes":{"deep":sum(1 for r in mild if r["a16"]<0.5),
        "persistent_mild":sum(1 for r in mild if 0.5<=r["a16"]<5),
        "clean":sum(1 for r in mild if r["a16"]>=5)},
      "det_le12":confusion("detP_le12"),"det_13_64":confusion("detP_13_64"),
      "det_any_1_64":confusion("detP_any"),
      "det_primitive_13_64":{lab:{"n":sum(1 for r in rows if r["label"]==lab),
        "detected":sum(1 for r in rows if r["label"]==lab and 13<=r["detP_any"]<=64)}
        for lab in ("deep","mild","clean")},
      "mild_persistent_primitive_13_64":sum(1 for r in rows if r["label"]=="mild"
        and 0.5<=r["a16"]<5 and 13<=r["detP_any"]<=64),
      "period_hist_le12":dict(sorted(hist12.items())),
      "period_hist_13_64":dict(sorted(hist1364.items()))}
    print(json.dumps(out,sort_keys=True))
if __name__=="__main__": main()
