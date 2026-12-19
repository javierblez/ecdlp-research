import base64,gzip,json,math,random,struct
B64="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"
J=32
PRED={5:15.5,6:88.4375,7:597.375}
ANCH={5:0.923,6:0.796}
COMBOS={0:"000",1:"001",2:"010",4:"100"}
Z=1.959963984540054
def cq(df,p):
 z=Z if p>.5 else -Z;a=df/2.0
 return max(0.0,2.0*a*(1.0-1.0/(9.0*a)+z/(3.0*math.sqrt(a)))**3)
def pci(n):
 return cq(2*n,.025)/2.0,cq(2*(n+1),.975)/2.0
def compute():
 raw=gzip.decompress(base64.b64decode(B64));assert len(raw)==106*34
 rows=[struct.unpack_from("<BBQ6I",raw,o) for o in range(0,len(raw),34)]
 out={};rng=random.Random(2013);B=2000
 for v in (0,1,2,4):
  rr=[r for r in rows if r[0]==v];n=len(rr);assert n>=20 and [r[1] for r in rr]==list(range(n))
  steps=sum(r[2] for r in rr);res={"combo":COMBOS[v],"tables":n,"steps":steps,"ks":{}}
  for k,ei,ni in ((5,3,4),(6,5,6),(7,7,8)):
   E=sum(r[ni] for r in rr);N=sum(r[ei] for r in rr);fac=2.0*(J**k);pr=PRED[k]
   cel=fac*E/N;rel=cel/pr;rst=fac*E/steps/pr;lo,hi=pci(E);bl=[];bs=[]
   for _ in range(B):
    E2=N2=S2=0
    for _ in range(n):
     x=rr[rng.randrange(n)];E2+=x[ni];N2+=x[ei];S2+=x[2]
    bl.append((fac*E2/N2)/pr);bs.append((fac*E2/S2)/pr)
   bl.sort();bs.sort();q=lambda a:[round(a[int(.025*len(a))],4),round(a[int(.975*len(a))],4)]
   res["ks"][k]={"events":E,"elig":N,"c_elig":round(cel,3),"ratio_elig":round(rel,4),
    "pois_ci_elig":[round(fac*lo/N/pr,4),round(fac*hi/N/pr,4)],"cluster_ci_elig":q(bl),
    "ratio_steps":round(rst,4),"pois_ci_steps":[round(fac*lo/steps/pr,4),round(fac*hi/steps/pr,4)],"cluster_ci_steps":q(bs)}
  r5,r6,r7=[res["ks"][k]["ratio_elig"] for k in (5,6,7)]
  res.update(ratio5=r5,ratio6=r6,ratio7=r7,c7_implied_geom=round(PRED[7]*r6*r6/r5,2))
  for k in (5,6):
   res["anchor%d_cluster"%k]=res["ks"][k]["cluster_ci_elig"][0]<=ANCH[k]<=res["ks"][k]["cluster_ci_elig"][1]
   res["anchor%d_pois"%k]=res["ks"][k]["pois_ci_elig"][0]<=ANCH[k]<=res["ks"][k]["pois_ci_elig"][1]
  assert res["ks"][7]["events"]>=300
  out["V%d"%v]=res
 both=[v for v in ("V0","V1","V2","V4") if out[v]["anchor5_cluster"] and out[v]["anchor6_cluster"]]
 return out,both
if __name__=="__main__":
 out,both=compute();vs=("V0","V1","V2","V4");ev=sum(out[v]["ks"][7]["events"] for v in vs)
 print(json.dumps({"ok":True,"task":"T-2013","variants":4,"tables":106,"events14":ev,"both_anchor_variants":both,
  "ratios":{v:[out[v]["ratio5"],out[v]["ratio6"],out[v]["ratio7"]] for v in vs},
  "c7_implied":{v:out[v]["c7_implied_geom"] for v in vs}},sort_keys=True,separators=(",",":")))
