#!/usr/bin/env python3
"""T-2042 fresh stdlib verifier: lzma+base64 per-table rows -> ratios, CIs, autocorr, verdict."""
import base64,json,lzma,math,random,struct,sys
N={5:248,6:2830,7:38232}; CP={k:N[k]/float(2**(k-1)) for k in N}
def gq(a,t):
 def P(a,x):
  if x<=0:return 0.0
  if x<a+1:
   ap=a;s=1.0/a;tm=s
   for _ in range(10000):
    ap+=1;tm*=x/ap;s+=tm
    if abs(tm)<abs(s)*1e-14:break
   return s*math.exp(-x+a*math.log(x)-math.lgamma(a))
  tiny=1e-300;b=x+1-a;c=1/tiny;d=1/b if b else 1/tiny;h=d
  for i in range(1,10000):
   an=-i*(i-a);b+=2;d=an*d+b
   if abs(d)<tiny:d=tiny
   c=b+an/c
   if abs(c)<tiny:c=tiny
   d=1/d;de=d*c;h*=de
   if abs(de-1)<1e-14:break
  return 1.0-math.exp(-x+a*math.log(x)-math.lgamma(a))*h
 lo,hi=0.0,max(1.0,a)
 while P(a,hi)<t:hi*=2
 for _ in range(100):
  mid=(lo+hi)/2
  if P(a,mid)<t:lo=mid
  else:hi=mid
 return (lo+hi)/2
def pci(n): return [0.0,0.0] if n==0 else [gq(n,0.025),gq(n+1,0.975)]
def dec(path):
 raw=lzma.decompress(base64.b64decode(open(path,'rb').read()))
 assert raw[:8]==b'T2042v1\x00' and raw[8]==7 and raw[9]==20
 off=10;out=[]
 for _ in range(7):
  ln=raw[off];off+=1;name=raw[off:off+ln].decode();off+=ln
  Jv,tg,sb=struct.unpack_from('<IIQ',raw,off);off+=16
  dg=struct.unpack_from('<5Q',raw,off);off+=40;rows=[]
  for _i in range(20):
   r=struct.unpack_from('<QIIIQQQ',raw,off);off+=44;rows.append(r)
  out.append((name,Jv,dg,rows))
 assert off==len(raw);return out
def an(name,Jv,dg,rows):
 ts=sum(r[0] for r in rows);e=[sum(r[j] for r in rows) for j in (1,2,3)];q=[sum(r[j] for r in rows) for j in (4,5,6)]
 re=[2.0*(Jv**k)*e[i]/q[i]/CP[k] for i,k in enumerate((5,6,7))]
 rt=[2.0*(Jv**k)*e[i]/ts/CP[k] for i,k in enumerate((5,6,7))]
 c7=re[2]*CP[7];lo,hi=pci(e[2]);pc=[c7*lo/e[2],c7*hi/e[2]] if e[2] else [0,0]
 rng=random.Random(2042042+sum((i+1)*ord(ch) for i,ch in enumerate(name)));bs=[]
 for _ in range(4000):
  se=sl=0
  for _j in range(20):
   r=rows[rng.randrange(20)];se+=r[3];sl+=r[6]
  bs.append(2.0*(Jv**7)*se/sl/CP[7])
 bs.sort();cc=[bs[int(.025*len(bs))],bs[int(.975*len(bs))-1]]
 n,s1,s2,s12,eq=dg;mean=s1/n;var=s2/n-mean*mean;cov=s12/n-mean*mean
 return {'re':[round(x,4) for x in re],'rt':[round(x,4) for x in rt],'c7':round(c7,2),'pc':[round(x,1) for x in pc],'cc':[round(x,4) for x in cc],'ac':[round(mean,5),round(var,5),round(cov/var if var else 0,6),round(eq/n,6)]}
def main():
 data=dec(sys.argv[1] if len(sys.argv)>1 else 'rows2042.b64');by={}
 for nm,Jv,dg,rows in data: by[nm]=an(nm,Jv,dg,rows)
 r7={k:v['re'][2] for k,v in by.items()}
 infl={k:round(r7[k]/r7['splitmix_low'],3) for k in by}
 red={k:round(r7['phi_high']/r7[k],3) for k in by}
 pf=round(r7['phi_low']/r7['splitmix_low'],3)
 fin=[k for k in by if 'xorshift' in k];alt=['knuth_high','bf_high']
 fr=max(red[k] for k in fin);ar=max(red[k] for k in alt)
 fg=fr>=10.0;ag=ar>=10.0;pw=pf<=3.0;at=any(by[k]['re'][2]>10.0 for k in alt);pi=pf>3.0
 sup=bool((fg or ag) and pw)
 tests={'infl_c7':infl,'red_c7':red,'phi_low_over_base':pf,'finalizer_ge10':bool(fg),'alt_ge10':bool(ag),'phi_low_within3':bool(pw),'alt_gt10_pred':bool(at),'phi_low_inflates':bool(pi),'hypothesis_supported':sup,'verdict':'supports' if sup else 'refutes'}
 print(json.dumps({'variants':by,'tests':tests},separators=(',',':'),sort_keys=True))
if __name__=='__main__': main()
