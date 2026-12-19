// Fresh no-dependency Rust abstract negation-class walk for T-2042.
use std::{env,fs::File,io::Write,sync::{Arc,atomic::{AtomicBool,AtomicU64,Ordering}},thread,time::{Duration,Instant}};
const M:u64=(1u64<<61)-1;
const CAP:u32=163840;
const ML:usize=16;
const LOG_Q:f64=-0.000244_170_851_147_213_7;
const PHI:u64=0x9E37_79B9_7F4A_7C15;
const KNUTH:u64=2654435761;
const BF:u64=0xBF58_476D_1CE4_E5B9;
#[inline(always)] fn mix(z:u64)->u64{
let mut z=z.wrapping_add(PHI);
z=(z^(z>>30)).wrapping_mul(BF);
z=(z^(z>>27)).wrapping_mul(0x94D0_49BB_1331_11EB);
z^(z>>31)
}
#[inline(always)] fn hash_bit(lo:u64)->bool{(mix(lo)>>63)&1!=0}
#[inline(always)] fn canon(v:u64)->u64{
if v==0{return 0;}
let w=M-v; let lo=if v<=w{v}else{w};
if hash_bit(lo){M-lo}else{lo}
}
#[inline(always)] fn idx_of(var:u32,c:u64,j:usize,shift:u32)->usize{
let m=(j-1) as u64;
let z=match var{
0=>mix(c),
1=>c.wrapping_mul(PHI)>>shift,
2=>c.wrapping_mul(PHI),
3=>c.wrapping_mul(KNUTH)>>shift,
4=>c.wrapping_mul(BF)>>shift,
5=>{let mut z=c.wrapping_mul(PHI); z^=z>>27; z=z.wrapping_mul(0x94D0_49BB_1331_11EB); z^=z>>29; z>>shift}
6=>{let mut z=c.wrapping_mul(PHI); z^=z<<13; z^=z>>7; z^=z<<17; z>>shift}
_=>mix(c)
};
(z&m) as usize
}
struct Rng(u64);
impl Rng{
#[inline(always)] fn next(&mut self)->u64{
self.0=self.0.wrapping_add(PHI);
let mut z=self.0;
z=(z^(z>>30)).wrapping_mul(BF);
z=(z^(z>>27)).wrapping_mul(0x94D0_49BB_1331_11EB);
z^(z>>31)
}
}
#[inline(always)] fn draw_dp(r:&mut Rng)->u32{
let x=((r.next()>>11) as f64+0.5)/((1u64<<53) as f64);
let g=(x.ln()/LOG_Q).floor() as i64+1;
if g<1{1}else if g>CAP as i64{CAP}else{g as u32}
}
#[inline(always)] fn fresh(r:&mut Rng)->u64{canon(1+r.next()%(M-1))}
struct Res{ev:[u64;17],el:[u64;17],hc:[u64;17],steps:u64,rr:u64,rd:u64,rc:u64,seed:u64,diag:[u64;5]}
fn main(){
let a:Vec<String>=env::args().collect();
let jsize:usize=a.get(1).map(|s|s.parse().unwrap()).unwrap_or(32);
let threads:usize=a.get(2).map(|s|s.parse().unwrap()).unwrap_or(20);
let target:u64=a.get(3).map(|s|s.parse().unwrap()).unwrap_or(300);
let maxs:f64=a.get(4).map(|s|s.parse().unwrap()).unwrap_or(240.0);
let sbase:u64=a.get(5).map(|s|s.parse().unwrap()).unwrap_or(0x2042_0000_0000_0000);
let var:u32=a.get(6).map(|s|s.parse().unwrap()).unwrap_or(0);
let outp:Option<String>=a.get(7).cloned();
assert!(jsize.is_power_of_two()&&jsize<=(1<<20));
let shift:u32=64-jsize.trailing_zeros();
let stop=Arc::new(AtomicBool::new(false));
let gl=Arc::new(AtomicU64::new(0));
let t0=Instant::now();
let mut hs=Vec::new();
for t in 0..threads{
let stop=stop.clone(); let gl=gl.clone();
let seed=sbase.wrapping_add((t as u64+1).wrapping_mul(0xD1B5_4A32_D192_ED03));
hs.push(thread::spawn(move||->Res{
let mut rng=Rng(seed);
let mut tab=vec![0u64;jsize];
for j in 0..jsize{tab[j]=1+rng.next()%(M-1);}
let mut ev=[0u64;17]; let mut el=[0u64;17]; let mut hc=[0u64;17];
let mut steps=0u64; let mut rr=0u64; let mut rd=0u64; let mut rc=0u64;
let mut hist=[0u64;ML]; let mut pos:usize=0; let mut tl:u32=0;
let mut c=fresh(&mut rng); let mut dp=draw_dp(&mut rng);
let deadline=Instant::now()+Duration::from_secs_f64(maxs);
let mask=ML-1; let mut chk:u32=0;
let mut n_idx=0u64; let mut sj=0u64; let mut sj2=0u64; let mut sjj=0u64; let mut eqadj=0u64; let mut pj=0u64;
loop{
let jj=idx_of(var,c,jsize,shift);
let ju=jj as u64;
sj+=ju; sj2+=ju*ju; sjj+=pj*ju; eqadj+=(pj==ju) as u64; pj=ju; n_idx+=1;
let s=c+tab[jj];
let raw=if s>=M{s-M}else{s};
let nc=canon(raw);
let l=if tl<ML as u32{tl as usize}else{ML};
hc[l]+=1;
let mut found:usize=0; let mut idx=pos; let mut k:usize=1;
while k<=l{idx=(idx+mask)&mask; if hist[idx]==nc{found=k;break;} k+=1;}
steps+=1;
if found!=0{
ev[found]+=1;
if found==14{let p=gl.fetch_add(1,Ordering::Relaxed); if target>0&&p+1>=target{stop.store(true,Ordering::Relaxed);}}
rr+=1; tl=0; pos=0; c=fresh(&mut rng); dp=draw_dp(&mut rng);
}else{
hist[pos]=nc; pos=(pos+1)&mask; tl+=1; c=nc;
if tl>=dp{rd+=1; tl=0; pos=0; c=fresh(&mut rng); dp=draw_dp(&mut rng);}
else if tl>=CAP{rc+=1; tl=0; pos=0; c=fresh(&mut rng); dp=draw_dp(&mut rng);}
}
chk+=1;
if chk>=(1<<20){
chk=0;
if stop.load(Ordering::Relaxed){break;}
if t==0&&Instant::now()>=deadline{stop.store(true,Ordering::Relaxed);break;}
}
}
let mut run=0u64;
for k in (1..=ML).rev(){run+=hc[k]; el[k]=run;}
Res{ev,el,hc,steps,rr,rd,rc,seed,diag:[n_idx,sj,sj2,sjj,eqadj]}
}));
}
let mut ev=[0u64;17]; let mut el=[0u64;17]; let mut hc=[0u64;17]; let mut steps=0u64; let mut rr=0u64; let mut rd=0u64; let mut rc=0u64; let mut diag=[0u64;5];
let mut rows:Vec<(usize,u64,[u64;17],[u64;17],[u64;17],u64)>=Vec::new();
for (ti,h) in hs.into_iter().enumerate(){
let r=h.join().unwrap();
for k in 0..=ML{ev[k]+=r.ev[k]; el[k]+=r.el[k]; hc[k]+=r.hc[k];}
for k in 0..5{diag[k]+=r.diag[k];}
steps+=r.steps; rr+=r.rr; rd+=r.rd; rc+=r.rc;
rows.push((ti,r.seed,r.ev,r.el,r.hc,r.steps));
}
let elapsed=t0.elapsed().as_secs_f64();
let names=["splitmix_low","phi_high","phi_low","knuth_high","bf_high","phi_xorshift_mult_high","phi_xorshift_high"];
let vn=if (var as usize)<names.len(){names[var as usize]}else{"unknown"};
let mut s=String::new();
s.push_str("{\n");
s.push_str(&format!("  \"engine\": \"engine2042-rust-v1\",\n  \"variant\": {},\n  \"variant_name\": \"{}\",\n  \"J\": {},\n  \"threads\": {},\n  \"dp_prob\": \"2^-12\",\n  \"trail_cap\": {},\n",var,vn,jsize,threads,CAP));
s.push_str(&format!("  \"seed_base\": \"{}\",\n  \"elapsed_s\": {:.6},\n  \"total_steps\": {},\n  \"total_events_lag14\": {},\n  \"steps_per_s\": {:.1},\n",sbase,elapsed,steps,ev[14],steps as f64/elapsed));
s.push_str(&format!("  \"restarts_repeat\": {},\n  \"restarts_dp\": {},\n  \"restarts_cap\": {},\n",rr,rd,rc));
s.push_str(&format!("  \"diag\": {{\"n_idx\": {}, \"sum_j\": {}, \"sum_j2\": {}, \"sum_jj\": {}, \"adj_eq\": {}}},\n",diag[0],diag[1],diag[2],diag[3],diag[4]));
s.push_str("  \"hist_len_counts\": [");
for k in 0..=ML{if k>0{s.push(',');}s.push_str(&hc[k].to_string());}
s.push_str("],\n  \"events\": {\n");
for k in 1..=ML{if k>1{s.push_str(",\n");}s.push_str(&format!("    \"{}\": {}",k,ev[k]));}
s.push_str("\n  },\n  \"elig\": {\n");
for k in 1..=ML{if k>1{s.push_str(",\n");}s.push_str(&format!("    \"{}\": {}",k,el[k]));}
s.push_str("\n  },\n  \"thread_rows\": [\n");
for (ri,row) in rows.iter().enumerate(){
let (ti,seed,e,le,h,tst)=row;
if ri>0{s.push_str(",\n");}
s.push_str(&format!("    {{\"thread\": {}, \"seed\": \"{}\", \"total_steps\": {}, \"events\": {{",ti,seed,tst));
for k in 1..=ML{if k>1{s.push_str(", ");}s.push_str(&format!("\"{}\": {}",k,e[k]));}
s.push_str("}, \"elig\": {");
for k in 1..=ML{if k>1{s.push_str(", ");}s.push_str(&format!("\"{}\": {}",k,le[k]));}
s.push_str("}}");
}
s.push_str("\n  ]\n}\n");
if let Some(p)=outp{File::create(p).unwrap().write_all(s.as_bytes()).unwrap();}
print!("{}",s);
}
