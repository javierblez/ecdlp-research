// T-1976 Rust harness. Build: rustc -O -C opt-level=3 -C codegen-units=1 -C target-cpu=native bench_bitcost.rs -o bench_bitcost.exe
use std::arch::x86_64::{_mm_lfence,_rdtsc};
use std::hint::black_box;
#[inline(always)]fn tsc()->u64{unsafe{_mm_lfence();let t=_rdtsc();_mm_lfence();t}}
#[cfg(windows)]mod aff{
#[link(name="kernel32")]extern "system"{fn GetCurrentThread()->isize;fn SetThreadAffinityMask(h:isize,m:usize)->usize;}
pub fn pin(c:usize)->bool{unsafe{SetThreadAffinityMask(GetCurrentThread(),1usize<<c)!=0}}
}
#[inline(always)]fn csub(r:u64,p:u64)->u64{let m=((r>=p)as u64).wrapping_neg();r-(p&m)}
trait Fld:Copy{
fn p(&self)->u64;fn one(&self)->u64;fn frm(&self,x:u64)->u64;fn can(&self,x:u64)->u64;
fn add(&self,a:u64,b:u64)->u64;fn sub(&self,a:u64,b:u64)->u64;fn mul(&self,a:u64,b:u64)->u64;
#[inline(always)]fn sqr(&self,a:u64)->u64{self.mul(a,a)}
fn pow(&self,a:u64,e:u64)->u64{let bits=64-e.leading_zeros();let mut r=a;for i in(0..bits-1).rev(){r=self.mul(r,r);if(e>>i)&1==1{r=self.mul(r,a)}}r}
#[inline(always)]fn inv(&self,a:u64)->u64{self.pow(a,self.p()-2)}
}
#[derive(Clone,Copy)]struct Pm<const K:u32,const C:u64>;
impl<const K:u32,const C:u64>Pm<K,C>{const P:u64=(1u64<<K)-C;const MASK:u64=(1u64<<K)-1;fn new()->Self{Pm}}
impl<const K:u32,const C:u64>Fld for Pm<K,C>{
#[inline(always)]fn p(&self)->u64{Self::P}
#[inline(always)]fn one(&self)->u64{1}
#[inline(always)]fn frm(&self,x:u64)->u64{x%Self::P}
#[inline(always)]fn can(&self,x:u64)->u64{x}
#[inline(always)]fn add(&self,a:u64,b:u64)->u64{csub(a+b,Self::P)}
#[inline(always)]fn sub(&self,a:u64,b:u64)->u64{if a>=b{a-b}else{a+Self::P-b}}
#[inline(always)]fn mul(&self,a:u64,b:u64)->u64{
let t=(a as u128)*(b as u128);let hi=(t>>K)as u64;let lo=(t as u64)&Self::MASK;
let x=(lo as u128)+(hi as u128)*(C as u128);let h2=(x>>K)as u64;let l2=(x as u64)&Self::MASK;
let r=csub(l2+h2*C,Self::P);csub(r,Self::P)
}
}
#[derive(Clone,Copy)]struct Mt{p:u64,np:u64,r2:u64,one:u64}
impl Mt{
fn new(p:u64)->Self{let mut inv=1u64;for _ in 0..6{inv=inv.wrapping_mul(2u64.wrapping_sub(p.wrapping_mul(inv)));}
let r=((1u128<<64)%(p as u128))as u64;let r2=((r as u128)*(r as u128)%(p as u128))as u64;Self{p,np:inv.wrapping_neg(),r2,one:r}}
#[inline(always)]fn mm(&self,a:u64,b:u64)->u64{
let t=(a as u128)*(b as u128);let m=(t as u64).wrapping_mul(self.np);
csub(((t+(m as u128)*(self.p as u128))>>64)as u64,self.p)
}
}
impl Fld for Mt{
#[inline(always)]fn p(&self)->u64{self.p}
#[inline(always)]fn one(&self)->u64{self.one}
#[inline(always)]fn frm(&self,x:u64)->u64{self.mm(x%self.p,self.r2)}
#[inline(always)]fn can(&self,x:u64)->u64{self.mm(x,1)}
#[inline(always)]fn add(&self,a:u64,b:u64)->u64{csub(a+b,self.p)}
#[inline(always)]fn sub(&self,a:u64,b:u64)->u64{if a>=b{a-b}else{a+self.p-b}}
#[inline(always)]fn mul(&self,a:u64,b:u64)->u64{self.mm(a,b)}
}
type P2=(u64,u64);#[derive(Clone,Copy)]struct J{x:u64,y:u64,z:u64}
fn aadd<F:Fld>(f:&F,p:P2,q:P2)->P2{
let lam=f.mul(f.sub(q.1,p.1),f.inv(f.sub(q.0,p.0)));
let x=f.sub(f.sub(f.sqr(lam),p.0),q.0);(x,f.sub(f.mul(lam,f.sub(p.0,x)),p.1))
}
fn adbl<F:Fld>(f:&F,p:P2,a:u64)->P2{
let x2=f.sqr(p.0);let num=f.add(f.add(f.add(x2,x2),x2),f.frm(a));
let lam=f.mul(num,f.inv(f.add(p.1,p.1)));let x=f.sub(f.sqr(lam),f.add(p.0,p.0));
(x,f.sub(f.mul(lam,f.sub(p.0,x)),p.1))
}
fn madd<F:Fld>(f:&F,p:J,q:P2)->J{
if p.z==0{return J{x:q.0,y:q.1,z:f.one()}}
let zz=f.sqr(p.z);let u2=f.mul(q.0,zz);let s2=f.mul(f.mul(q.1,p.z),zz);let h=f.sub(u2,p.x);
let hh=f.sqr(h);let i=f.add(f.add(hh,hh),f.add(hh,hh));let j=f.mul(h,i);
let rr=f.add(f.sub(s2,p.y),f.sub(s2,p.y));let v=f.mul(p.x,i);
let x3=f.sub(f.sub(f.sqr(rr),j),f.add(v,v));let yj=f.mul(p.y,j);
let y3=f.sub(f.mul(rr,f.sub(v,x3)),f.add(yj,yj));let zh=f.add(p.z,h);
J{x:x3,y:y3,z:f.sub(f.sub(f.sqr(zh),zz),hh)}
}
fn jdbl<F:Fld>(f:&F,p:J,a:u64)->J{
if p.z==0||p.y==0{return J{x:0,y:f.one(),z:0}}
let aa=f.sqr(p.x);let bb=f.sqr(p.y);let cc=f.sqr(bb);let xb=f.add(p.x,bb);
let mut dd=f.sub(f.sub(f.sqr(xb),aa),cc);dd=f.add(dd,dd);let mut ee=f.add(f.add(aa,aa),aa);
let af=f.frm(a);if af!=0{let z2=f.sqr(p.z);let z4=f.sqr(z2);ee=f.add(ee,f.mul(af,z4));}
let ff=f.sqr(ee);let x3=f.sub(ff,f.add(dd,dd));let c2=f.add(cc,cc);let c4=f.add(c2,c2);let c8=f.add(c4,c4);
let y3=f.sub(f.mul(ee,f.sub(dd,x3)),c8);let yz=f.mul(p.y,p.z);J{x:x3,y:y3,z:f.add(yz,yz)}
}
fn jaff<F:Fld>(f:&F,p:J)->P2{let zi=f.inv(p.z);let z2=f.sqr(zi);(f.mul(p.x,z2),f.mul(p.y,f.mul(z2,zi)))}
fn test<F:Fld>(f:&F,name:&str){
let p=f.p()as u128;for(a,b)in[(2u64,3u64),(12345,p as u64-7),(f.p()-1,7)]{
assert_eq!(f.can(f.mul(f.frm(a),f.frm(b))),((a as u128*b as u128)%p)as u64,"mul {}",name);
let x=f.frm(a);assert_eq!(f.can(f.mul(x,f.inv(x))),1,"inv {}",name);}
let q=(f.frm(1),f.frm(2));let p0=aadd(f,adbl(f,q,3),q);
let j=madd(f,J{x:p0.0,y:p0.1,z:f.one()},q);assert_eq!(jaff(f,j),aadd(f,p0,q),"madd {}",name);
assert_eq!(jaff(f,jdbl(f,J{x:p0.0,y:p0.1,z:f.one()},3)),adbl(f,p0,3),"dbl {}",name);
}
fn batch<F:Fld>(f:&F,q:P2,a:u64,b:usize,batches:usize,reps:usize)->f64{
let mut v=Vec::with_capacity(reps);
for r in 0..reps+1{
let mut xs=vec![0u64;b];let mut ys=xs.clone();let mut dx=xs.clone();let mut dy=xs.clone();
let mut cur=adbl(f,q,a);let mut next=aadd(f,cur,q);
for i in 0..b{cur=next;next=aadd(f,cur,q);xs[i]=cur.0;ys[i]=cur.1;dx[i]=f.sub(q.0,cur.0);dy[i]=f.sub(q.1,cur.1);}
let mut pref=vec![0u64;b];let t=tsc();
for _ in 0..batches{
pref[0]=dx[0];for i in 1..b{pref[i]=f.mul(pref[i-1],dx[i]);}
let mut acc=f.inv(pref[b-1]);
for i in(1..b).rev(){
let id=f.mul(acc,pref[i-1]);acc=f.mul(acc,dx[i]);let lam=f.mul(dy[i],id);
let x3=f.sub(f.sub(f.sqr(lam),xs[i]),q.0);let y3=f.sub(f.mul(lam,f.sub(xs[i],x3)),ys[i]);
xs[i]=x3;ys[i]=y3;dx[i]=f.sub(q.0,x3);dy[i]=f.sub(q.1,y3);
}
let lam=f.mul(dy[0],acc);let x3=f.sub(f.sub(f.sqr(lam),xs[0]),q.0);let y3=f.sub(f.mul(lam,f.sub(xs[0],x3)),ys[0]);
xs[0]=x3;ys[0]=y3;dx[0]=f.sub(q.0,x3);dy[0]=f.sub(q.1,y3);
}
let d=tsc()-t;black_box(xs[0]);if r>=1{v.push(d as f64/(batches*b)as f64);}
}
v.sort_by(|a,b|a.partial_cmp(b).unwrap());v[v.len()/2]
}
macro_rules!meas{($reps:expr,$iters:expr,$st:ident=$init:expr,{$($body:tt)*})=>{{
let mut$st=$init;let mut v=Vec::with_capacity($reps);
for r in 0..$reps+2{let t0=tsc();for _ in 0..$iters{$($body)*}let d=tsc()-t0;black_box(&$st);if r>=2{v.push(d as f64/$iters as f64);}}
v.sort_by(|a,b|a.partial_cmp(b).unwrap());v[v.len()/2]
}};}
fn row<F:Fld>(f:F,name:&str,k:u32,c:u32)->String{
test(&f,name);let q=(f.frm(1),f.frm(2));let p0=aadd(&f,adbl(&f,q,3),q);
let seed=f.frm(67891);let mul=meas!(61,20000,x=f.frm(12345),{x=f.mul(x,seed);});
let sqr=meas!(61,20000,x=f.frm(12345),{x=f.sqr(x);});
let inv=meas!(61,200,x=f.frm(12345),{x=f.inv(x);});
let maddc=meas!(61,3000,pj=J{x:p0.0,y:p0.1,z:f.one()},{pj=madd(&f,pj,q);});
let dblc=meas!(61,3000,dj=J{x:p0.0,y:p0.1,z:f.one()},{dj=jdbl(&f,dj,3);});
let mut parts=Vec::new();
for&b in&[1usize,2,4,8,16,32,64,128,256]{
let est=1500.0/(b as f64)+150.0;let batches=std::cmp::max(20,(450000.0/(b as f64*est))as usize);
let m=batch(&f,q,3,b,batches,41);parts.push(format!("{:.1}",m));
}
format!("\"f\":\"{}\",\"k\":{},\"p\":{},\"c\":{},\"mul\":{:.3},\"sqr\":{:.3},\"inv\":{:.1},\"madd\":{:.2},\"dbl\":{:.1},\"B\":[{}]",name,k,f.p(),c,mul,sqr,inv,maddc,dblc,parts.join(","))
}
fn main(){
let pinned={#[cfg(windows)]{aff::pin(2)}#[cfg(not(windows))]{false}};
let a=row(Pm::<32,5>::new(),"pm_k32_5",32,5);
let a2=row(Mt::new(2654435789),"mont_general_32",32,0);
let b=row(Pm::<44,17>::new(),"pm_k44_17",44,17);
let b2=row(Mt::new(10872568911929),"mont_general_44",44,0);
let c=row(Pm::<52,524289>::new(),"pm_k52_524289",52,524289);
let c2=row(Mt::new(2783377641436387),"mont_general_52",52,0);
println!("{{\"task\":\"T-1976\",\"W\":64,\"pinned_cpu\":2,\"pin_ok\":{},\"rows\":[{{{}}},{{{}}},{{{}}},{{{}}},{{{}}},{{{}}}]}}",pinned,a,a2,b,b2,c,c2);
}
