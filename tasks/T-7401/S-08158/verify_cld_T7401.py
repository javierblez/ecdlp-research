import json
import math
import random
import statistics
import sys
import time
SEED=738611
N_CURVES=60
P_GEN_LO=1<<15
P_GEN_HI=1<<16
KMAX=14
def primes_upto(n):
 sieve=bytearray(b"\x01")*(n+1)
 sieve[0:2]=b"\x00\x00"
 for i in range(2,int(math.isqrt(n))+1):
  if sieve[i]:
   sieve[i*i:n+1:i]=b"\x00"*(((n-i*i)//i)+1)
 return [i for i in range(2,n+1) if sieve[i]]
SMALL_PRIMES=primes_upto(2000)
def is_prime_small(n):
 if n<2:
  return False
 for q in SMALL_PRIMES:
  if q*q>n:
   return True
  if n%q==0:
   return n==q
 return True
def next_prime_from(n):
 if n<=2:
  return 2
 if n%2==0:
  n+=1
 while not is_prime_small(n):
  n+=2
 return n
def is_squarefree(n):
 n=abs(n)
 for q in SMALL_PRIMES:
  q2=q*q
  if q2>n:
   break
  if n%q2==0:
   return False
 return True
def factor_int(n):
 f={}
 for q in SMALL_PRIMES:
  if q*q>n:
   break
  while n%q==0:
   f[q]=f.get(q,0)+1
   n//=q
 if n>1:
  f[n]=f.get(n,0)+1
 return f
def egcd(a,b):
 old_r,r=a,b
 old_s,s=1,0
 old_t,t=0,1
 while r:
  q=old_r//r
  old_r,r=r,old_r-q*r
  old_s,s=s,old_s-q*s
  old_t,t=t,old_t-q*t
 if old_r<0:
  old_r,old_s,old_t=-old_r,-old_s,-old_t
 return old_r,old_s,old_t
def reduce_form(a,b,c):
 D=b*b-4*a*c
 while True:
  r=b%(2*a)
  if r>a:
   r-=2*a
  if r!=b:
   b=r
   c=(b*b-D)//(4*a)
  if a>c or (a==c and b<0):
   a,b,c=c,-b,a
   continue
  if (abs(b)==a or a==c) and b<0:
   b=-b
   c=(b*b-D)//(4*a)
   continue
  return (a,b,c)
def compose_forms(f1,f2):
 a1,b1,c1=f1
 a2,b2,c2=f2
 D=b1*b1-4*a1*c1
 f=(1-D)//4
 m1=(1-b1)//2
 m2=(1-b2)//2
 s=(b1+b2)//2
 vecs=((a1*a2,0),(-a1*m2,a1),(-a2*m1,a2),(m1*m2-f,s))
 g=0
 vx=0
 for x,y in vecs:
  if y==0:
   continue
  if g==0:
   if y>0:
    g,vx=y,x
   else:
    g,vx=-y,-x
  else:
   gg,u,v=egcd(g,y)
   vx=u*vx+v*x
   g=gg
 if g==0:
  raise ValueError("degenerate composition")
 A=0
 for x,y in vecs:
  pure=x-(y//g)*vx
  A=math.gcd(A,abs(pure))
 if A==0:
  A=1
 assert A*g==a1*a2
 assert vx%g==0
 Ap=A//g
 Bp=(vx//g)%Ap
 b3=(1+2*Bp)%(2*Ap)
 c3=(b3*b3-D)//(4*Ap)
 return reduce_form(Ap,b3,c3)
def reduced_forms(D):
 forms=[]
 amax=math.isqrt((-D)//3)
 while 3*(amax+1)*(amax+1)<=-D:
  amax+=1
 while 3*amax*amax>-D:
  amax-=1
 for a in range(1,amax+1):
  for b in range(-a,a+1):
   num=b*b-D
   if num%(4*a):
    continue
   c=num//(4*a)
   if c<a:
    continue
   if (abs(b)==a or a==c) and b<0:
    continue
   forms.append((a,b,c))
 return forms
def inv_form(f):
 a,b,c=f
 return reduce_form(a,-b,c)
def splitting_prime_form(D,l):
 if D%l==0:
  return None
 if pow(D%l,(l-1)//2,l)!=1:
  return None
 root=None
 for r in range(1,l):
  if (r*r-D)%l==0:
   root=r
   break
 if root is None:
  return None
 b=root if root%2==1 else l-root
 if b%2==0:
  b+=l
 if b>l:
  b-=2*l
 c=(b*b-D)//(4*l)
 return reduce_form(l,b,c)
def legendre_table(p):
 leg=[-1]*p
 leg[0]=0
 for i in range(1,(p+1)//2):
  leg[(i*i)%p]=1
 return leg
def point_count(p,a,b,leg,cubes):
 S=0
 for x in range(p):
  S+=leg[(cubes[x]+a*x+b)%p]
 return p+1+S
def poly_mul_mod3(x,y,a,b,p):
 x0,x1,x2=x
 y0,y1,y2=y
 c0=x0*y0
 c1=x0*y1+x1*y0
 c2=x0*y2+x1*y1+x2*y0
 c3=x1*y2+x2*y1
 c4=x2*y2
 r0=(c0-b*c3)%p
 r1=(c1-a*c3-b*c4)%p
 r2=(c2-a*c4)%p
 return (r0,r1,r2)
def poly_gcd(f,g,p):
 def trim(v):
  while v and v[-1]%p==0:
   v.pop()
  return v
 f=trim([c%p for c in f])
 g=trim([c%p for c in g])
 while g:
  f=f[:]
  while len(f)>=len(g):
   coef=f[-1]*pow(g[-1],p-2,p)%p
   shift=len(f)-len(g)
   for i in range(len(g)):
    f[shift+i]=(f[shift+i]-coef*g[i])%p
   trim(f)
  f,g=g,f
 return f
def cubic_has_no_root(p,a,b):
 res=(1,0,0)
 base=(0,1,0)
 e=p
 while e:
  if e&1:
   res=poly_mul_mod3(res,base,a,b,p)
  e>>=1
  if e:
   base=poly_mul_mod3(base,base,a,b,p)
 g=poly_gcd([b,a,0,1],[res[0],(res[1]-1)%p,res[2]],p)
 return len(g)==1
def generate_curves():
 rng=random.Random(SEED)
 curves=[]
 seen_D=set()
 tried=counted=primes_tried=0
 p=None
 leg=cubes=None
 for _attempt in range(400000):
  if p is None:
   p=next_prime_from(rng.randrange(P_GEN_LO,P_GEN_HI))
   leg=legendre_table(p)
   cubes=[(x*x%p)*x%p for x in range(p)]
   primes_tried+=1
  a=rng.randrange(p)
  b=rng.randrange(p)
  if (4*a*a*a+27*b*b)%p==0:
   continue
  tried+=1
  if not cubic_has_no_root(p,a,b):
   continue
  counted+=1
  r=point_count(p,a,b,leg,cubes)
  if not is_prime_small(r):
   continue
  t=p+1-r
  D=t*t-4*p
  if D>=0 or D%4!=1 or not is_squarefree(D) or D in seen_D:
   continue
  h=len(reduced_forms(D))
  if h<60 or h>350:
   continue
  seen_D.add(D)
  curves.append({"p":p,"a":a,"b":b,"r":r,"t":t,"D":D,"h":h})
  p=None
  if len(curves)>=N_CURVES:
   break
 return curves,tried,counted,primes_tried
def pow_form(f,n,compose,ident):
 result=ident
 base=f
 while n>0:
  if n&1:
   result=compose(result,base)
  n>>=1
  if n:
   base=compose(base,base)
 return result
def element_order(f,group_order,p,compose,ident):
 order=group_order
 while order>1 and pow_form(f,order//p,compose,ident)==ident:
  order//=p
 return order
def decompose_group(forms,ident,compose,h):
 factors=factor_int(h)
 bases=[]
 orders=[]
 for p,e in sorted(factors.items()):
  pe=p**e
  Gp=[f for f in forms if pow_form(f,pe,compose,ident)==ident]
  assert len(Gp)==pe
  ord_map={f:element_order(f,pe,p,compose,ident) for f in Gp}
  H={ident}
  H_list=[ident]
  total=1
  while total<pe:
   best=None
   best_ord=0
   for x in Gp:
    if x in H:
     continue
    o=ord_map[x]
    if o<=best_ord:
     continue
    if pow_form(x,o//p,compose,ident) in H:
     continue
    best=x
    best_ord=o
   assert best is not None
   bases.append(best)
   orders.append(best_ord)
   powers=[ident]
   for _ in range(1,best_ord):
    powers.append(compose(powers[-1],best))
   new_list=[]
   for hv in H_list:
    for pv in powers:
     new_list.append(compose(hv,pv))
   H_list=new_list
   H=set(H_list)
   total*=best_ord
   assert len(H)==total
  assert total==pe
 r=len(bases)
 base_powers=[]
 for g,o in zip(bases,orders):
  pw=[ident]
  for _ in range(1,o):
   pw.append(compose(pw[-1],g))
  base_powers.append(pw)
 items=[((0,)*r,ident)]
 for idx,(o,pw) in enumerate(zip(orders,base_powers)):
  new_items=[]
  for coord,form in items:
   for z in range(o):
    c=list(coord)
    c[idx]=z
    new_items.append((tuple(c),compose(form,pw[z])))
  items=new_items
 assert len(items)==h
 coord_of={}
 for coord,form in items:
  assert form not in coord_of
  coord_of[form]=coord
 assert len(coord_of)==h
 prod=1
 for o in orders:
  prod*=o
 assert prod==h
 return bases,orders,coord_of
def group_data(D,cv):
 forms=reduced_forms(D)
 h=len(forms)
 assert h==cv["h"]
 ident=reduce_form(1,1,(1-D)//4)
 assert ident in forms
 memo={}
 def compose(f1,f2):
  key=(f1,f2)
  val=memo.get(key)
  if val is None:
   val=compose_forms(f1,f2)
   memo[key]=val
  return val
 gens=[]
 for l in SMALL_PRIMES:
  if l==2:
   continue
  if (D%l)!=0 and pow(D%l,(l-1)//2,l)==1:
   f=splitting_prime_form(D,l)
   if f is not None:
    gens.append((l,f))
  if len(gens)>=KMAX:
   break
 assert len(gens)>=KMAX
 bases,orders,coord_of=decompose_group(forms,ident,compose,h)
 r=len(bases)
 gen_ls=[l for l,_ in gens]
 gen_forms=[f for _,f in gens]
 gen_coords=[coord_of[f] for f in gen_forms]
 for f in forms:
  assert compose(f,ident)==f
  assert compose(f,inv_form(f))==ident
 lrng=random.Random((abs(D)*1000003+17)&0xFFFFFFFF)
 for _ in range(40):
  f1=forms[lrng.randrange(h)]
  f2=forms[lrng.randrange(h)]
  f3=forms[lrng.randrange(h)]
  assert compose(compose(f1,f2),f3)==compose(f1,compose(f2,f3))
  c1=coord_of[f1]
  c2=coord_of[f2]
  csum=tuple((c1[t]+c2[t])%orders[t] for t in range(r))
  assert coord_of[compose(f1,f2)]==csum
 for l,f in gens:
  a,b,c=f
  assert b*b-4*a*c==D
  assert (D%l)!=0 and pow(D%l,(l-1)//2,l)==1
 return {"forms":forms,"h":h,"ident":ident,"compose":compose,
   "orders":orders,"gen_ls":gen_ls,"gen_forms":gen_forms,
   "gen_coords":gen_coords,"B":len(bases)}
def char_tuple_iter(orders):
 r=len(orders)
 j=[0]*r
 if r==0:
  yield ()
  return
 while True:
  yield tuple(j)
  idx=0
  while idx<r:
   j[idx]+=1
   if j[idx]<orders[idx]:
    break
   j[idx]=0
   idx+=1
  if idx==r:
   return
def is_bipartite_cayley(orders,gen_coords,k,h):
 r=len(orders)
 zero=(0,)*r
 color={zero:0}
 frontier=[zero]
 gens=gen_coords[:k]
 while frontier:
  nf=[]
  for c in frontier:
   col=color[c]
   for g in gens:
    for sign in (1,-1):
     nc=tuple((c[t]+sign*g[t])%orders[t] for t in range(r))
     if nc==c:
      return False
     if nc in color:
      if color[nc]==col:
       return False
     else:
      color[nc]=1-col
      nf.append(nc)
  frontier=nf
 return True
def sub_witness(orders,H,gens):
 r=len(orders); z=(0,)*r
 def dbl(x):return tuple((2*x[t])%orders[t] for t in range(r))
 Hs=set(H); two={dbl(x) for x in H}; span=set(two); tag={x:0 for x in two}; d=0
 for g in gens:
  if g in span:continue
  bit=1<<d; d+=1; ns=set(span); nt=dict(tag)
  for x in span:
   y=tuple((x[t]+g[t])%orders[t] for t in range(r)); ns.add(y); nt[y]=tag[x]|bit
  span,tag=ns,nt
 assert span==Hs
 rows=[[tag[g],1] for g in gens]; rank=0
 for col in range(d):
  piv=next((i for i in range(rank,len(rows)) if (rows[i][0]>>col)&1),None)
  if piv is None:continue
  rows[rank],rows[piv]=rows[piv],rows[rank]
  for i in range(len(rows)):
   if i!=rank and ((rows[i][0]>>col)&1):rows[i][0]^=rows[rank][0]; rows[i][1]^=rows[rank][1]
  rank+=1
 return 0 if any(m==0 and r2==1 for m,r2 in rows) else 1<<(d-rank)
def analyze_curve(ci,cv):
 D=cv["D"]; group=group_data(D,cv); orders=group["orders"]; gc=group["gen_coords"]
 h=group["h"]; r=len(orders); even=[t for t in range(r) if orders[t]%2==0]; sig=len(even)
 tD=len(factor_int(abs(D))); assert sig==tD-1
 gw=[0]*KMAX
 for mask in range(1<<sig):
  sel=[even[b] for b in range(sig) if (mask>>b)&1]
  for i in range(KMAX):
   par=sum(gc[i][t] for t in sel)
   if (par&1)==1:gw[i]+=1
   else:break
 z=(0,)*r; H=[z]; cn=[]; sw=[]
 for k in range(1,KMAX+1):
  g=gc[k-1]; og=1; cur=g
  while cur!=z:cur=tuple((cur[t]+g[t])%orders[t] for t in range(r)); og+=1
  ns=set(); nl=[]
  for h0 in H:
   cur=h0
   for _ in range(og):
    if cur not in ns:ns.add(cur); nl.append(cur)
    cur=tuple((cur[t]+g[t])%orders[t] for t in range(r))
  H=nl; cn.append(1 if len(H)==h else 0); w=sub_witness(orders,H,gc[:k]); sw.append(w)
  if cn[-1]:assert w==gw[k-1]
 # full character DFT+Plancherel
 lam=[[] for _ in range(KMAX)]
 for j in char_tuple_iter(orders):
  pref=0.0
  for i in range(KMAX):
   c=gc[i]; ph=0.0
   for t in range(r):
    if c[t]:ph+=j[t]*c[t]*(2.0*math.pi/orders[t])
   pref+=math.cos(ph); lam[i].append(pref/(i+1))
 pl=True; lm=[]; spb=[]
 for k in range(1,KMAX+1):
  vals=lam[k-1]; m=min(vals); lm.append(round(m,9))
  assert all(-1.0-1e-9<=x<=1.0+1e-9 for x in vals)
  mult={}
  for i in range(k):
   for zf in (group["gen_forms"][i],inv_form(group["gen_forms"][i])):mult[zf]=mult.get(zf,0)+1
  es=h*mult.get(group["ident"],0)/(2.0*k); eq=h*sum(x*x for x in mult.values())/(4.0*k*k)
  ok=abs(sum(vals)-es)<1e-7 and abs(sum(x*x for x in vals)-eq)<1e-7; pl=pl and ok
  b=abs(m+1.0)<1e-8; spb.append(1 if b else 0); assert b==(sw[k-1]>0)
 sb=[]
 for k in range(1,KMAX+1):
  b=is_bipartite_cayley(orders,gc,k,h); sb.append(1 if b else 0)
  if not b:
   while len(sb)<KMAX:sb.append(0)
   break
 assert sb==[1 if x>0 else 0 for x in sw] and spb==sb
 gb=[1 if x>0 else 0 for x in gw]; pb=[1 if x>0 else 0 for x in sw]
 kg=next((k for k in range(1,KMAX+1) if gw[k-1]==0),KMAX+1)
 ks=next((k for k in range(1,KMAX+1) if sw[k-1]==0),KMAX+1)
 ke=next((k for k in range(1,KMAX+1) if sb[k-1]==0),KMAX+1)
 assert ks==ke
 return {"i":ci,"p":cv["p"],"a":cv["a"],"b":cv["b"],"r":cv["r"],"t":cv["t"],"D":D,
  "h":h,"tD":tD,"sig":sig,"ord":orders,"gp":group["gen_ls"],"gw":gw,"sw":sw,
  "cn":cn,"sb":sb,"gb":gb,"pb":pb,"sp":spb,"lm":lm,"pl":pl,"kg":kg,"ks":ks,"ke":ke}
def rankdata(vals):
 order=sorted(range(len(vals)),key=lambda i:vals[i]); ranks=[0.0]*len(vals); i=0
 while i<len(order):
  j=i
  while j+1<len(order) and vals[order[j+1]]==vals[order[i]]:j+=1
  avg=(i+j)/2.0+1.0
  for t in range(i,j+1):ranks[order[t]]=avg
  i=j+1
 return ranks
def spearman(xs,ys):
 rx=rankdata(xs); ry=rankdata(ys); n=len(xs); mx=sum(rx)/n; my=sum(ry)/n
 cov=sum((rx[i]-mx)*(ry[i]-my) for i in range(n)); vx=sum((a-mx)**2 for a in rx); vy=sum((b-my)**2 for b in ry)
 return cov/math.sqrt(vx*vy) if vx>0 and vy>0 else 0.0
def hist(vals):
 hh={}
 for kk in vals:
  key=str(kk) if kk<=KMAX else ">14"; hh[key]=hh.get(key,0)+1
 return hh
def main():
 t0=time.time(); curves,tried,counted,pr=generate_curves(); gen=time.time()-t0
 assert len(curves)==N_CURVES
 recs=[analyze_curve(i,cv) for i,cv in enumerate(curves)]; elapsed=time.time()-t0
 counts=[]; mism=[]
 for k in range(1,KMAX+1):
  s=sum(x["sb"][k-1] for x in recs); wg=sum(x["gb"][k-1] for x in recs)
  ws=sum(x["pb"][k-1] for x in recs); sp=sum(x["sp"][k-1] for x in recs); cn=sum(x["cn"][k-1] for x in recs)
  counts.append({"k":k,"conn":cn,"struct":s,"global":wg,"sub":ws,"spec":sp,"gmis":abs(s-wg),"smis":abs(s-ws)})
  mism+=[{"ci":x["i"],"k":k,"D":x["D"],"h":x["h"],"sig":x["sig"],"conn":bool(x["cn"][k-1]),"sb":bool(x["sb"][k-1]),"gw":x["gw"][k-1],"sw":x["sw"][k-1]} for x in recs if x["sb"][k-1]!=x["gb"][k-1]]
 k_ens={nm:next((c["k"] for c in counts if c[nm]==0),KMAX+1) for nm in ("struct","global","sub")}
 sigtab=[]
 for sg in sorted(set(x["sig"] for x in recs)):
  rs=[x for x in recs if x["sig"]==sg]; a=[x["ks"] for x in rs]; b=[x["kg"] for x in rs]
  sigtab.append({"sigma":sg,"n":len(rs),"ks_vals":sorted(a),"ks_hist":hist(a),"ks_med":statistics.median(a),"ks_mean":round(sum(a)/len(a),6),"kg_vals":sorted(b),"kg_hist":hist(b),"kg_med":statistics.median(b),"kg_mean":round(sum(b)/len(b),6)})
 def mono(v):return all(v[i]<=v[i+1] for i in range(len(v)-1))
 smed=[r["ks_med"] for r in sigtab]; smean=[r["ks_mean"] for r in sigtab]; gmed=[r["kg_med"] for r in sigtab]; gmean=[r["kg_mean"] for r in sigtab]
 xs=[x["sig"] for x in recs]; kss=[x["ks"] for x in recs]; kgs=[x["kg"] for x in recs]
 gmis=sum(c["gmis"] for c in counts); smis=sum(c["smis"] for c in counts); gmc=sum(1 for m in mism if m["conn"])
 out={"ok":True,"task":"T-7401","seed":SEED,"curves":N_CURVES,"p_range":[P_GEN_LO,P_GEN_HI],"h_range_generation":[60,350],
  "p_bits":sorted(set(cv["p"].bit_length() for cv in curves)),"generation_stats":{"tried":tried,"point_counted":counted,"primes_tried":pr,"gen_time_s":round(gen,3)},
  "h_range_observed":[min(cv["h"] for cv in curves),max(cv["h"] for cv in curves)],"bipartite_counts_k1_to_14":counts,"k_star_ensemble":k_ens,
  "global_genus_mismatches_total":gmis,"subgroup_quad_mismatches_total":smis,"global_genus_mismatches_on_connected_pairs":gmc,
  "connected_pairs_of_840":sum(c["conn"] for c in counts),"global_genus_mismatch_records":mism,"sigma_2rank_table":sigtab,
  "monotonic_median_subgroup":mono(smed),"monotonic_mean_subgroup":mono(smean),"monotonic_median_global":mono(gmed),"monotonic_mean_global":mono(gmean),
  "spearman_sigma_vs_k_transition_subgroup":round(spearman(xs,kss),6),"spearman_sigma_vs_k_transition_global":round(spearman(xs,kgs),6),
  "all_plancherel_ok":all(x["pl"] for x in recs),"structural_equals_subgroup_witness_all_840":smis==0,
  "spectral_equals_structural_all_840":all(x["sp"]==x["sb"] for x in recs),"all_transition_matches_subgroup":all(x["ks"]==x["ke"] for x in recs),
  "no_sub_sqrt_claim":True,"elapsed_s":round(elapsed,3),"rows":recs}
 print("curves=%d primes=%d tried=%d counted=%d gen=%.2fs total=%.2fs h=[%d,%d]"%(N_CURVES,pr,tried,counted,gen,elapsed,out["h_range_observed"][0],out["h_range_observed"][1]))
 for c in counts:print("k=%2d conn=%2d struct=%2d global=%2d sub=%2d spec=%2d gmis=%d smis=%d"%(c["k"],c["conn"],c["struct"],c["global"],c["sub"],c["spec"],c["gmis"],c["smis"]))
 print("gmis=%d(conn %d) smis=%d k*ens=%s"%(gmis,gmc,smis,k_ens))
 for r in sigtab:print("sigma=%d n=%d ks med=%.2f mean=%.2f hist=%s kg med=%.2f mean=%.2f hist=%s"%(r["sigma"],r["n"],r["ks_med"],r["ks_mean"],r["ks_hist"],r["kg_med"],r["kg_mean"],r["kg_hist"]))
 print("mono sub=%s/%s glob=%s/%s spearman sub/glob=%.4f/%.4f planch=%s"%(mono(smed),mono(smean),mono(gmed),mono(gmean),out["spearman_sigma_vs_k_transition_subgroup"],out["spearman_sigma_vs_k_transition_global"],out["all_plancherel_ok"]))
 print("ECDLP_RESULT_JSON: "+json.dumps(out,separators=(",",":"),sort_keys=True),flush=True)
 return 0
if __name__=="__main__":
 sys.exit(main())
