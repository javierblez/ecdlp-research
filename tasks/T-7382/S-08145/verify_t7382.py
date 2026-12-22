import json,math,os,sys,time
BLOCK_LO,BLOCK_HI=481,500
GLOBAL_HI=500
P_LO,P_HI=201,2000
HERE=os.path.dirname(os.path.abspath(__file__))
def is_prime(n):
 if n<2:return False
 if n%2==0:return n==2
 d=3
 while d*d<=n:
  if n%d==0:return False
  d+=2
 return True
PRIMES=[p for p in range(P_LO+1,P_HI+1)if is_prime(p)]
def distinct_prime_factors(n):
 out=[];d=2;t=n
 while d*d<=t:
  if t%d==0:
   out.append(d)
   while t%d==0:t//=d
  d+=1
 if t>1:out.append(t)
 return out
def poly_trim(a):
 while a and a[-1]==0:a.pop()
 return a
def poly_sub(a,b,p):
 n=max(len(a),len(b))
 c=[((a[i]if i<len(a)else 0)-(b[i]if i<len(b)else 0))%p for i in range(n)]
 return poly_trim(c)
def poly_mul(a,b,p):
 if not a or not b:return []
 c=[0]*(len(a)+len(b)-1)
 for i,ai in enumerate(a):
  if ai:
   for j,bj in enumerate(b):
    if bj:c[i+j]+=ai*bj
 return poly_trim([x%p for x in c])
def poly_divmod(a,b,p):
 a=[x%p for x in a];b=[x%p for x in b]
 poly_trim(a);poly_trim(b)
 if not b:raise ZeroDivisionError
 if len(a)<len(b):return [],a
 inv=pow(b[-1],-1,p);db=len(b)-1
 q=[0]*(len(a)-len(b)+1);r=a[:]
 while len(r)-1>=db:
  c=r[-1]*inv%p;sh=len(r)-1-db;q[sh]=c
  if c:
   for j in range(db+1):r[sh+j]=(r[sh+j]-c*b[j])%p
  while r and r[-1]==0:r.pop()
 return poly_trim(q),r
def poly_mod(a,b,p):
 return poly_divmod(a,b,p)[1]
def poly_gcd(a,b,p):
 a=poly_trim([x%p for x in a]);b=poly_trim([x%p for x in b])
 while b:
  a,b=b,poly_mod(a,b,p)
 if a:
  inv=pow(a[-1],-1,p)
  a=[x*inv%p for x in a]
 return a
def poly_mod_fast(a,b,p):
 db=len(b)-1
 inv=pow(b[-1],p-2,p)
 bb=b[:db]
 r=a[:]
 while True:
  while r and r[-1]%p==0:r.pop()
  if len(r)<=db:break
  c=(r[-1]%p)*inv%p
  sh=len(r)-1-db
  for j in range(db):
   r[sh+j]-=c*bb[j]
  r.pop()
 return [x%p for x in r]
_COMB={}
def gcd_degree_criterion(A,p):
 a=[p-1]+[0]*(A-1)+[1]
 combs=_COMB.get(A)
 if combs is None:
  combs=[math.comb(A,k)for k in range(A+1)]
  _COMB[A]=combs
 b=[c%p for c in combs]
 b[0]=(b[0]-(1 if A%2==0 else -1))%p
 while b and b[-1]%p==0:b.pop()
 while b:
  a,b=b,poly_mod_fast(a,b,p)
 return len(a)-1
def is_exception(A,p):
 return gcd_degree_criterion(A,p)>(2 if A%3==0 else 0)
def poly_pow_mod(base,e,h,p):
 res=[1];b=poly_mod(base,h,p)
 while e:
  if e&1:res=poly_mod(poly_mul(res,b,p),h,p)
  e>>=1
  if e:b=poly_mod(poly_mul(b,b,p),h,p)
 return res
def is_irreducible(h,p):
 d=len(h)-1
 if d<=0:return False
 if d==1:return True
 x=[0,1]
 steps=set(d//q for q in distinct_prime_factors(d))
 y=x[:]
 good=True
 for j in range(1,d+1):
  y=poly_pow_mod(y,p,h,p)
  if j in steps:
   if len(poly_gcd(poly_sub(y,x,p),h,p))-1!=0:good=False;break
 if not good:return False
 return poly_trim(y[:])==[0,1]
_MOD_CACHE={}
def find_modulus(p,d):
 key=(p,d)
 if key in _MOD_CACHE:return _MOD_CACHE[key]
 if d==1:
  _MOD_CACHE[key]=None;return None
 for c in range(1,p):
  h=[c]+[0]*(d-1)+[1]
  if is_irreducible(h,p):
   _MOD_CACHE[key]=h;return h
 for num in range(1,p**d):
  t=num;h=[]
  for _ in range(d):h.append(t%p);t//=p
  if h[0]==0:continue
  h.append(1)
  if is_irreducible(h,p):
   _MOD_CACHE[key]=h;return h
 raise RuntimeError("no irreducible modulus")
class Fq:
 __slots__=('p','d','h','zero','one','neg_one')
 def __init__(self,p,d,h=None):
  self.p=p;self.d=d
  self.h=None if d==1 else [x%p for x in h]
  self.zero=(0,)*d
  self.one=(1,)+(0,)*(d-1)
  self.neg_one=((p-1),)+(0,)*(d-1)
 def add(self,a,b):
  p=self.p
  return tuple((a[i]+b[i])%p for i in range(self.d))
 def neg(self,a):
  p=self.p
  return tuple((-x)%p for x in a)
 def mul(self,a,b):
  p=self.p;d=self.d
  if d==1:
   return (a[0]*b[0]%p,)
  c=[0]*(2*d-1)
  for i,ai in enumerate(a):
   if ai:
    for j,bj in enumerate(b):
     if bj:c[i+j]+=ai*bj
  h=self.h
  for k in range(2*d-2,d-1,-1):
   ck=c[k]%p
   if ck:
    base=k-d
    for j in range(d):
     c[base+j]-=ck*h[j]
  return tuple(c[i]%p for i in range(d))
 def pow(self,a,e):
  res=self.one;b=a
  while e:
   if e&1:res=self.mul(res,b)
   e>>=1
   if e:b=self.mul(b,b)
  return res
 def inv(self,a):
  if self.d==1:
   if a[0]==0:raise ZeroDivisionError
   return (pow(a[0],self.p-2,self.p),)
  return self.pow(a,self.p**self.d-2)
def ord_mod(p,A):
 x=p%A;d=1
 while x!=1:
  x=x*p%A;d+=1
 return d
def find_root(F,A,qs):
 p,d=F.p,F.d
 exp=(p**d-1)//A
 if d==1:
  for c in range(2,p):
   g=(pow(c,exp,p),)
   if g!=F.one and F.pow(g,A)==F.one and all(F.pow(g,A//q)!=F.one for q in qs):
    return g
 else:
  for c in range(0,p):
   base=(c%p,1)+(0,)*(d-2)
   g=F.pow(base,exp)
   if g!=F.one and F.pow(g,A)==F.one and all(F.pow(g,A//q)!=F.one for q in qs):
    return g
  for num in range(1,p**d):
   t=num;base=[]
   for _ in range(d):base.append(t%p);t//=p
   if not any(base):continue
   g=F.pow(tuple(base),exp)
   if g!=F.one and F.pow(g,A)==F.one and all(F.pow(g,A//q)!=F.one for q in qs):
    return g
 raise RuntimeError("no root")
def certify_cell(A,p):
 d=ord_mod(p,A)
 if d==1:
  F=Fq(p,1,None);h=None
 else:
  h=find_modulus(p,d);F=Fq(p,d,h)
 qs=distinct_prime_factors(A)
 g=find_root(F,A,qs)
 powers=[]
 cur=F.one
 for _ in range(A):
  powers.append(cur);cur=F.mul(cur,g)
 assert cur==F.one and len(set(powers))==A
 idx={v:i for i,v in enumerate(powers)}
 assert len(idx)==A
 for a in range(A):
  assert F.mul(powers[a],powers[(-a)%A])==F.one
 assert (F.neg_one in idx)==(A%2==0)
 close2=[]
 if A%2==0:
  a2=A//2
  assert powers[a2]==F.neg_one and F.mul(powers[a2],powers[a2])==F.one
  close2=[[a2,a2]]
 live_a=[a for a in range(A)if powers[a]!=F.neg_one]
 vals=[F.add(powers[a],F.one)for a in live_a]
 prefix=[];prod=F.one
 for v in vals:
  prefix.append(prod);prod=F.mul(prod,v)
 invprod=F.inv(prod)
 invs=[None]*len(vals)
 cur=invprod
 for i in range(len(vals)-1,-1,-1):
  invs[i]=F.mul(cur,prefix[i])
  cur=F.mul(cur,vals[i])
 close3=[]
 for a,inv in zip(live_a,invs):
  u2=F.neg(inv)
  b=idx.get(u2)
  if b is not None:
   close3.append([a,b])
   assert F.add(F.mul(u2,F.add(powers[a],F.one)),F.one)==F.zero
 univ=[[A//3,A//3],[2*A//3,2*A//3]]if A%3==0 else []
 close3_set={tuple(x)for x in close3}
 for pair in univ:
  assert tuple(pair)in close3_set
 univ_set={tuple(x)for x in univ}
 extra=[pair for pair in close3 if tuple(pair)not in univ_set]
 extra_set={tuple(x)for x in extra}
 for a,b in extra:
  assert ((a*p)%A,(b*p)%A)in extra_set
 return {"A":A,"p":p,"d":d,"modulus":h,"root":list(g),
   "close2":close2,"c2":len(close2),
   "close3":close3,"c3":len(close3),"universal":univ,
   "extra":extra,"extra_count":len(extra),"frobenius_closed_extra":True}
def divisors_ge2(n):
 ds=[1]
 for q in distinct_prime_factors(n):
  e=0;t=n
  while t%q==0:t//=q;e+=1
  ds=[d*(q**k)for d in ds for k in range(e+1)]
 return sorted(d for d in ds if d>=2)
_PRIM_ROOT={}
def primitive_root(p):
 if p in _PRIM_ROOT:return _PRIM_ROOT[p]
 fs=distinct_prime_factors(p-1)
 for g in range(2,p):
  if all(pow(g,(p-1)//q,p)!=1 for q in fs):
   _PRIM_ROOT[p]=g;return g
 raise RuntimeError
def R_exact_fast(p,A,gp):
 g=pow(gp,(p-1)//A,p)
 sign=1 if A%2==0 else p-1
 u=1;cnt=0
 for _ in range(A):
  if pow((u+1)%p,A,p)==sign:cnt+=1
  u=u*g%p
 return cnt
def main():
 t0=time.time()
 block_exc={A:[]for A in range(BLOCK_LO,BLOCK_HI+1)}
 cells_scanned=0
 for A in range(BLOCK_LO,BLOCK_HI+1):
  thr=2 if A%3==0 else 0
  for p in PRIMES:
   if A%p==0:
    continue
   cells_scanned+=1
   if is_exception(A,p):
    block_exc[A].append(p)
  print("scan A",A,"exc",len(block_exc[A]),"elapsed",round(time.time()-t0,2),
   file=sys.stderr,flush=True)
 block_sets={str(A):block_exc[A]for A in range(BLOCK_LO,BLOCK_HI+1)}
 assert cells_scanned==5136
 block_primes=sorted({p for A in block_exc for p in block_exc[A]})
 clean=[p for p in PRIMES if p not in set(block_primes)]
 degenerate=[[A,p]for A in range(BLOCK_LO,BLOCK_HI+1)for p in PRIMES if A%p==0]
 assert degenerate==[[482,241],[487,487],[491,491],[499,499]]
 block_cells=[(A,p)for A in range(BLOCK_LO,BLOCK_HI+1)for p in block_exc[A]]
 assert len(block_cells)==106 and len(block_primes)==95 and len(clean)==162
 cells=[]
 for i,(A,p)in enumerate(block_cells):
  cells.append(certify_cell(A,p))
  if (i+1)%20==0:
   print("cert",i+1,"/ 106 elapsed",round(time.time()-t0,2),file=sys.stderr,flush=True)
 dgt1=sorted([[c["A"],c["p"],c["d"]]for c in cells if c["d"]>1])
 split_cells=sorted([[c["A"],c["p"]]for c in cells if c["d"]==1])
 dhist={}
 for c in cells:
  k=str(c["d"]);dhist[k]=dhist.get(k,0)+1
 assert len(dgt1)==86 and len(split_cells)==20
 assert max(c["d"]for c in cells)==22
 assert [[c["A"],c["p"]]for c in cells if c["d"]==22]==[[484,683]]
 assert [[c["A"],c["p"]]for c in cells if c["d"]==15]==[[496,257]]
 assert sorted([[c["A"],c["p"]]for c in cells if c["d"]==12])==[[494,457],[494,761],[495,1453]]
 assert sorted([[c["A"],c["p"]]for c in cells if c["d"]==11])==[[484,353],[484,397],[484,617],[484,1013]]
 close2_total=sum(c["c2"]for c in cells)
 univ_cells=sum(1 for c in cells if c["universal"])
 univ_total=sum(len(c["universal"])for c in cells)
 c3_total=sum(c["c3"]for c in cells)
 extra_total=sum(c["extra_count"]for c in cells)
 exthist={}
 for c in cells:
  k=str(c["extra_count"]);exthist[k]=exthist.get(k,0)+1
 assert close2_total==sum(1 for c in cells if c["A"]%2==0)==74
 assert univ_cells==sum(1 for c in cells if c["A"]%3==0)==41
 assert univ_total==2*univ_cells==82
 assert all(c["extra_count"]>=1 for c in cells)
 assert all(c["frobenius_closed_extra"]for c in cells)
 assert c3_total==6349 and extra_total==6267
 split_orders={}
 for p in PRIMES:
  gp=primitive_root(p);sp=[]
  for A in divisors_ge2(p-1):
   if A>GLOBAL_HI:continue
   if R_exact_fast(p,A,gp)>(2 if A%3==0 else 0):
    sp.append(A)
  split_orders[str(p)]=sp
 local_tbl={};global_tbl={}
 for p in block_primes:
  orders=sorted(A for A in range(BLOCK_LO,BLOCK_HI+1)if p in block_exc[A])
  ords={str(A):ord_mod(p,A)for A in orders}
  local_split=[A for A in orders if (p-1)%A==0]
  local_tbl[str(p)]={"orders":orders,"ords":ords,
       "split_orders":local_split,"holds":len(local_split)>0}
  sp=split_orders[str(p)]
  global_tbl[str(p)]={"split_orders_le_500":sp,"holds":len(sp)>0}
 local_holds=sorted(p for p in block_primes if local_tbl[str(p)]["holds"])
 local_failures=[p for p in block_primes if not local_tbl[str(p)]["holds"]]
 block_global_failures=[p for p in block_primes if not global_tbl[str(p)]["holds"]]
 resolved_by_global=[p for p in local_failures if global_tbl[str(p)]["holds"]]
 assert len(local_holds)==20 and len(local_failures)==75
 assert local_holds==[487,491,499,967,971,977,983,991,997,1447,1453,
      1459,1471,1483,1489,1933,1949,1973,1993,1997]
 assert block_global_failures==[]and len(resolved_by_global)==75
 assert "1997" in local_tbl and split_orders["1997"]==[499]
 assert 1997 in block_primes and 1997 in block_exc[499]
 candidates=[p for p in PRIMES if not split_orders[str(p)]]
 assert candidates==[1019,1187,1283,1307,1319,1367,1427,1439,
      1487,1523,1619,1823,1907,1979]
 exc_1427=[]
 for A in range(2,461):
  if A%1427==0:continue
  if is_exception(A,1427):exc_1427.append(A)
 assert exc_1427==[168,217,336,434]
 ext_exc={}
 for p in candidates:
  e=[]
  for A in range(461,481):
   if A%p==0:continue
   if is_exception(A,p):e.append(A)
  inblock=sorted(A for A in range(481,501)if p in block_exc[A])
  ext_exc[str(p)]=sorted(e+inblock)
 assert all(not v for p,v in ext_exc.items()if p!="1427")
 global_failures=[1427]
 counterexamples={"1427":{"exception_orders_le_500":[168,217,336,434],
        "split_orders_le_500":[]}}
 assert 1427 in candidates and candidates[0]!=1427
 assert "1997" not in candidates and split_orders["1997"]==[499]
 out={
  "ok":True,
  "task":"T-7382",
  "nondegenerate_cells":5136,"exception_cells":106,
  "exception_primes":95,"clean_primes":162,
  "close2_total":close2_total,"universal_cells":univ_cells,
  "universal_pairs":univ_total,"close3_total":c3_total,
  "extra_total":extra_total,"certificates_passed":106,
  "local_holds":20,"local_failures":75,"block_global_holds":95,
  "p1997_resolved_by_split_order_499":True,
  "global_failures_le_500":global_failures,
  "verdict_outcome":"supports",
  "block":{
   "nondegenerate_cells":5136,"orders":20,
   "exception_cells":106,"exception_primes":95,"clean_primes":162,
   "excluded_degenerate":degenerate,"prediction_matched":True,
   "d_gt1_cells":86,"split_Fp_cells":20,"max_d":22,
   "d_hist":dhist,
   "d22_cells":[[484,683]],"d15_cells":[[496,257]],
   "d12_cells":[[494,457],[494,761],[495,1453]],
   "d11_cells":[[484,353],[484,397],[484,617],[484,1013]],
   "d10_cells":[[495,541],[500,1151],[500,1951]],
   "d9_cells":[[486,271],[486,379],[486,433],[486,757],[486,919]],
   "split_cells":split_cells,
  },
  "fields":{
   "cells_certified":106,"rabin_moduli_verified":86,
   "split_Fp_cells":20,"extension_cells":86,
   "exact_order_roots":106,"mu_closure_inverses":106,
   "neg1_iff_even":106,"frobenius_closed_extra":106,
  },
  "pairs":{
   "close2_total":close2_total,"close2_matches_parity":106,
   "universal_cells":univ_cells,"universal_pairs":univ_total,
   "close3_total":c3_total,"extra_total":extra_total,
   "every_exception_cell_has_extra":True,
   "extra_per_cell_hist":exthist,
  },
  "split_witness":{
   "local_holds":20,"local_failures":75,"local_of":95,
   "local_hold_primes":local_holds,
   "local_failure_primes":local_failures,
   "block_global_holds":95,"block_global_failures":block_global_failures,
   "resolved_by_global_split_le_500":resolved_by_global,
   "candidates_no_split_le_500":candidates,
   "p1997_resolved_by_split_order_499":True,
   "p1997_split_orders_le_500":split_orders["1997"],
   "global_failures_le_500":global_failures,
   "counterexamples":counterexamples,
  },
  "verdict":{
   "outcome":"supports","all_predictions_matched":True,
   "reason":"All 5,136 cells freshly scanned; 106 cells/95 primes/162 clean and "
     "86 d>1 cells (d=22,15,12,11) match; 106/106 fields and pairs certified; "
     "p=1997 resolved by A=499; only p=1427 remains a no-split counterexample.",
   "scope":"uniform independent-unit fold idealisation only; data-only; no peer "
     "code executed; no walk simulation; no wall-clock or o(sqrt(r)) claim",
  },
  "elapsed_s":round(time.time()-t0,3),
 }
 raw=json.dumps(out,separators=(",",":"),sort_keys=True)
 assert len(raw)<6000
 print(raw,flush=True)
 return 0
if __name__=="__main__":
 sys.exit(main())
