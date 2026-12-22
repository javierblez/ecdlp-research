import Mathlib.Tactic
set_option maxRecDepth 100000
set_option maxHeartbeats 2000000

def bls156R (u:ℤ):ℤ :=
  (1:ℤ)+u^2-u^6-u^8+u^12+u^14-u^18-u^20+u^24-u^28-u^30+u^34+u^36-u^40-u^42+u^46+u^48

def peval:List ℤ→ℤ→ℤ
  | [], _ => 0
  | c::cs, u => c+u*peval cs u
def padd:List ℤ→List ℤ→List ℤ
  | [], ys => ys
  | xs, [] => xs
  | x::xs, y::ys => (x+y)::padd xs ys
def pneg (p:List ℤ):List ℤ:=p.map (fun c => -c)
def psub (p q:List ℤ):List ℤ:=padd p (pneg q)
def pscale (c:ℤ) (p:List ℤ):List ℤ:=p.map (fun y => c*y)

lemma peval_map_neg (p:List ℤ) (u:ℤ):peval (p.map (fun c => -c)) u=-peval p u:=by
  induction p with
  | nil => simp [peval]
  | cons x xs ih => simp [peval, ih]; ring
lemma peval_map_mul (c:ℤ) (p:List ℤ) (u:ℤ):peval (p.map (fun y => c*y)) u=c*peval p u:=by
  induction p with
  | nil => simp [peval]
  | cons x xs ih => simp [peval, ih]; ring
lemma peval_pneg (p:List ℤ) (u:ℤ):peval (pneg p) u=-peval p u:=peval_map_neg p u
lemma peval_padd (p q:List ℤ) (u:ℤ):peval (padd p q) u=peval p u+peval q u:=by
  induction p generalizing q with
  | nil => simp [padd, peval]
  | cons x xs ih =>
    cases q with
    | nil => simp [padd, peval]
    | cons y ys => simp [padd, peval, ih]; ring
lemma peval_psub (p q:List ℤ) (u:ℤ):peval (psub p q) u=peval p u-peval q u:=by
  simp [psub, peval_padd, peval_pneg]; ring
lemma peval_pscale (c:ℤ) (p:List ℤ) (u:ℤ):peval (pscale c p) u=c*peval p u:=
  peval_map_mul c p u

def phiZ:List ℤ:=
  [1,0,1,0,0,0,-1,0,-1,0,0,0,1,0,1,0,0,0,-1,0,-1,0,
   0,0,1,0,0,0,-1,0,-1,0,0,0,1,0,1,0,0,0,-1,0,-1,0,
   0,0,1,0,1]
lemma peval_phiZ (u:ℤ):peval phiZ u=bls156R u:=by
  simp [phiZ, peval, bls156R]; ring
lemma phiZ_len:phiZ.length=49:=by decide
def lastC:List ℤ→ℤ
  | [] => 0
  | [c] => c
  | _::cs => lastC cs

lemma phiZ_last:lastC phiZ=1:=by decide

def dropLast:List ℤ→List ℤ
  | [] => []
  | [_] => []
  | x::xs => x::dropLast xs

lemma length_dropLast (p:List ℤ) (hp:p≠[]):(dropLast p).length+1=p.length:=by
  induction p with
  | nil => exact (hp rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp [dropLast]
    | cons y ys =>
      have hdrop:dropLast (x::y::ys)=x::dropLast (y::ys):=rfl
      rw [hdrop]
      simp
      have hih:=ih (show (y::ys)≠[] by simp)
      simp at hih ⊢
      omega

lemma peval_dropLast (p:List ℤ) (u:ℤ) (hz:lastC p=0):
    peval (dropLast p) u=peval p u:=by
  induction p with
  | nil => simp [dropLast, peval]
  | cons x xs ih =>
    cases xs with
    | nil =>
      simp [lastC] at hz
      simp [dropLast, peval, hz]
    | cons y ys =>
      have hlast:lastC (y::ys)=0:=by simpa [lastC] using hz
      simp [dropLast, peval, ih hlast]

lemma length_padd (p q:List ℤ):(padd p q).length=max p.length q.length:=by
  induction p generalizing q with
  | nil => simp [padd]
  | cons x xs ih =>
    cases q with
    | nil => simp [padd]
    | cons y ys => simp [padd, ih]
lemma length_pneg (p:List ℤ):(pneg p).length=p.length:=by simp [pneg]
lemma length_psub (p q:List ℤ):(psub p q).length=max p.length q.length:=by
  simp [psub, length_padd, length_pneg]
lemma length_pscale (c:ℤ) (p:List ℤ):(pscale c p).length=p.length:=by simp [pscale]

lemma lastC_pscale (c:ℤ) (p:List ℤ) (hp:p≠[]):
    lastC (pscale c p)=c*lastC p:=by
  induction p with
  | nil => exact (hp rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp [pscale, lastC]
    | cons y ys =>
      simp [pscale, lastC]
      exact ih (by simp)
lemma lastC_pneg (p:List ℤ) (hp:p≠[]):lastC (pneg p)=-(lastC p):=by
  induction p with
  | nil => exact (hp rfl).elim
  | cons x xs ih =>
    cases xs with
    | nil => simp [pneg, lastC]
    | cons y ys =>
      simp [pneg, lastC]
      exact ih (by simp)
lemma lastC_padd (p q:List ℤ) (h:p.length=q.length) (hp:p≠[]):
    lastC (padd p q)=lastC p+lastC q:=by
  induction p generalizing q with
  | nil => exact (hp rfl).elim
  | cons x xs ih =>
    cases q with
    | nil => simp at h
    | cons y ys =>
      have hlen:xs.length=ys.length:=by simpa using h
      cases xs with
      | nil =>
        have:ys=[]:=List.length_eq_zero_iff.mp (by simpa using hlen.symm)
        subst this
        simp [padd, lastC]
      | cons y2 ys2 =>
        have hys:ys ≠ []:=by
          intro hz
          subst hz
          simp at hlen
        have htail:padd (y2::ys2) ys ≠ []:=by
          intro hz
          have hl:=congrArg List.length hz
          simp [length_padd] at hl
        simp only [padd]
        cases hpadd:padd (y2::ys2) ys with
        | nil => exact (htail hpadd).elim
        | cons z zs =>
          simp [lastC]
          rw [← hpadd]
          exact ih ys hlen (by simp)

def reduceOnce (s:List ℤ):List ℤ:=
  if s.length<49 then s
  else dropLast (psub s (pscale (lastC s) phiZ))

lemma reduceOnce_len (s:List ℤ) (hs:s.length≤49):(reduceOnce s).length≤48:=by
  unfold reduceOnce
  by_cases h:s.length<49
  · rw [ite_eq_left h]; omega
  · rw [ite_eq_right h]
    have hs49:s.length=49:=by omega
    have hsublen:(psub s (pscale (lastC s) phiZ)).length=49:=by
      simp [length_psub, length_pscale, phiZ_len, hs49]
    have hsubne:psub s (pscale (lastC s) phiZ)≠[]:=by
      intro hz
      have hl:=congrArg List.length hz
      rw [hsublen] at hl
      simp at hl
    have:=length_dropLast _ hsubne
    omega

lemma reduceOnce_eval (s:List ℤ) (u:ℤ) (hs:s.length≤49):
    bls156R u ∣ peval s u-peval (reduceOnce s) u:=by
  unfold reduceOnce
  by_cases h:s.length<49
  · rw [ite_eq_left h]; simp
  · rw [ite_eq_right h]
    have hs49:s.length=49:=by omega
    have hsne:s≠[]:=by intro hz; subst hz; simp at hs49
    have hpne:pscale (lastC s) phiZ≠[]:=by
      intro hz
      have hl:=congrArg List.length hz
      simp [length_pscale, phiZ_len] at hl
    have hlen:(pscale (lastC s) phiZ).length=s.length:=by
      simp [length_pscale, phiZ_len, hs49]
    have hlast:lastC (psub s (pscale (lastC s) phiZ))=0:=by
      have hp:=lastC_padd s (pneg (pscale (lastC s) phiZ)) hlen.symm hsne
      have hn:=lastC_pneg (pscale (lastC s) phiZ) hpne
      have hl:=lastC_pscale (lastC s) phiZ (by
        intro hz; have hl:=congrArg List.length hz; simp [phiZ_len] at hl)
      change lastC (padd s (pneg (pscale (lastC s) phiZ)))=0
      rw [hp, hn, hl, phiZ_last]
      ring
    have hdrop:=peval_dropLast (psub s (pscale (lastC s) phiZ)) u hlast
    refine ⟨lastC s, ?_⟩
    rw [hdrop, peval_psub, peval_pscale, peval_phiZ]
    ring

def reduceAll:List ℤ→List ℤ
  | [] => []
  | c::cs => reduceOnce (padd [c] (0::reduceAll cs))

lemma reduceAll_len (f:List ℤ):(reduceAll f).length≤48:=by
  induction f with
  | nil => simp [reduceAll]
  | cons c cs ih =>
    simp [reduceAll]
    apply reduceOnce_len
    have: (padd [c] (0::reduceAll cs)).length≤49:=by
      simp [length_padd]
      omega
    exact this

lemma reduceAll_eval (f:List ℤ) (u:ℤ):
    bls156R u ∣ peval f u-peval (reduceAll f) u:=by
  induction f with
  | nil => simp [reduceAll, peval]
  | cons c cs ih =>
    simp [reduceAll]
    have hlen:(padd [c] (0::reduceAll cs)).length≤49:=by
      have:=reduceAll_len cs
      simp [length_padd]
      omega
    have hstep:=reduceOnce_eval (padd [c] (0::reduceAll cs)) u hlen
    have heval:peval (padd [c] (0::reduceAll cs)) u=c+u*peval (reduceAll cs) u:=by
      simp [peval_padd, peval]
    rcases ih with ⟨a, ha⟩
    rcases hstep with ⟨b, hb⟩
    refine ⟨u*a+b, ?_⟩
    have:peval (c::cs) u=c+u*peval cs u:=by simp [peval]
    rw [this]
    calc
      c+u*peval cs u-peval (reduceOnce (padd [c] (0::reduceAll cs))) u
          = (c+u*peval (reduceAll cs) u-peval (reduceOnce (padd [c] (0::reduceAll cs))) u) +
            u*(peval cs u-peval (reduceAll cs) u) := by ring
      _ = bls156R u*b+u*(bls156R u*a) := by
            rw [← heval, hb, ha]
      _ = bls156R u*(u*a+b) := by ring


def bls156R52 (u:ℤ):ℤ:=u^52-u^26+1
def bls156ThreeP (u:ℤ):ℤ:=(u-1)^2*bls156R52 u+3*u
def bls156A (u:ℤ):ℤ:=-u^27+u^26+2*u+1
def bls156B (u:ℤ):ℤ:=-2*u^27+2*u^26+u-1
def eisensteinNorm (a b:ℤ):ℤ:=a^2-a*b+b^2
def eisensteinTrace (a b:ℤ):ℤ:=2*a-b

lemma bls156_R52_factor (u:ℤ):
    bls156R52 u=(u^4-u^2+1)*bls156R u:=by
  simp [bls156R52, bls156R]
  ring

theorem bls156_cm_norm_trace (u:ℤ):
    eisensteinNorm (bls156A u) (bls156B u)=3*bls156ThreeP u ∧
      eisensteinTrace (bls156A u) (bls156B u)=3*(u+1):=by
  constructor
  · unfold eisensteinNorm bls156A bls156B bls156ThreeP bls156R52
    ring
  · unfold eisensteinTrace bls156A bls156B
    ring

theorem bls156_g1_factor (u:ℤ):
    bls156ThreeP u-3*u=(u-1)^2*(u^4-u^2+1)*bls156R u:=by
  simp [bls156ThreeP, bls156_R52_factor]
  ring

def bls156Q78 (u:ℤ):ℤ:=
  1-u^2+u^4+u^26-u^28+u^30

def bls156Q156 (u:ℤ):ℤ:=
  -1+u^2-u^4-u^26+u^28-u^30+u^78-u^80+u^82+u^104-u^106+u^108

theorem bls156_dvd_u78_add_one (u:ℤ):
    bls156R u ∣ u^78+1:=by
  refine ⟨bls156Q78 u, ?_⟩
  simp [bls156R, bls156Q78]
  ring

theorem bls156_dvd_u156_sub_one (u:ℤ):
    bls156R u ∣ u^156-1:=by
  refine ⟨bls156Q156 u, ?_⟩
  simp [bls156R, bls156Q156]
  ring

def pmul:List ℤ→List ℤ→List ℤ
  | [], _ => []
  | x::xs, ys => padd (pscale x ys) (0::pmul xs ys)

lemma peval_pmul (p q:List ℤ) (u:ℤ):peval (pmul p q) u=peval p u*peval q u:=by
  induction p with
  | nil => simp [pmul, peval]
  | cons x xs ih =>
    simp [pmul, peval_padd, peval_pscale, peval, ih]
    ring

lemma peval_mem_zero (p:List ℤ) (u:ℤ) (h:∀ c∈p, c=0):peval p u=0:=by
  induction p with
  | nil => simp [peval]
  | cons c cs ih =>
    have hc:c=0:=h c (by simp)
    have hcs:∀ x∈cs, x=0:=fun x hx => h x (by simp [hx])
    simp [peval, hc, ih hcs]

lemma peval_all_zero (p:List ℤ) (u:ℤ) (h:p.all (fun c => c=0)=true):
    peval p u=0:=
  peval_mem_zero p u (fun c hc => of_decide_eq_true (List.all_eq_true.mp h c hc))

def cong (u a b:ℤ):Prop:=bls156R u ∣ a-b

lemma cong_refl (u a:ℤ):cong u a a:=by
  simp [cong]

lemma cong_symm {u a b:ℤ} (h:cong u a b):cong u b a:=by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  calc
    b-a = -(a-b) := by ring
    _ = -(bls156R u*k) := by rw [hk]
    _ = bls156R u*(-k) := by ring

lemma cong_trans {u a b c:ℤ} (h1:cong u a b) (h2:cong u b c):cong u a c:=by
  rcases h1 with ⟨k, hk⟩
  rcases h2 with ⟨m, hm⟩
  refine ⟨k+m, ?_⟩
  calc
    a-c = (a-b)+(b-c) := by ring
    _ = bls156R u*k+bls156R u*m := by rw [hk, hm]
    _ = bls156R u*(k+m) := by ring

lemma cong_add {u a a' b b':ℤ} (h1:cong u a a') (h2:cong u b b'):
    cong u (a+b) (a'+b'):=by
  rcases h1 with ⟨k, hk⟩
  rcases h2 with ⟨m, hm⟩
  refine ⟨k+m, ?_⟩
  calc
    a+b-(a'+b') = (a-a')+(b-b') := by ring
    _ = bls156R u*k+bls156R u*m := by rw [hk, hm]
    _ = bls156R u*(k+m) := by ring

lemma cong_neg {u a a':ℤ} (h:cong u a a'):cong u (-a) (-a'):=by
  rcases h with ⟨k, hk⟩
  refine ⟨-k, ?_⟩
  calc
    -a-(-a') = -(a-a') := by ring
    _ = -(bls156R u*k) := by rw [hk]
    _ = bls156R u*(-k) := by ring

lemma cong_sub {u a a' b b':ℤ} (h1:cong u a a') (h2:cong u b b'):
    cong u (a-b) (a'-b'):=by
  simpa [sub_eq_add_neg] using cong_add h1 (cong_neg h2)

lemma cong_mul {u a a' b b':ℤ} (h1:cong u a a') (h2:cong u b b'):
    cong u (a*b) (a'*b'):=by
  rcases h1 with ⟨k, hk⟩
  rcases h2 with ⟨m, hm⟩
  refine ⟨a*m+b'*k, ?_⟩
  calc
    a*b-a'*b' = a*(b-b')+b'*(a-a') := by ring
    _ = a*(bls156R u*m)+b'*(bls156R u*k) := by rw [hk, hm]
    _ = bls156R u*(a*m+b'*k) := by ring

lemma cong_reduce (f:List ℤ) (u:ℤ):cong u (peval f u) (peval (reduceAll f) u):=
  reduceAll_eval f u

lemma cong_of_eq {u a b:ℤ} (h:a=b):cong u a b:=by
  simp [cong, h]

def eMulVal (x y:ℤ × ℤ):ℤ × ℤ:=
  (x.1*y.1-x.2*y.2, x.1*y.2+x.2*y.1-x.2*y.2)

def eNormVal (x:ℤ × ℤ):ℤ:=eisensteinNorm x.1 x.2

lemma eMul_comm (x y:ℤ × ℤ):eMulVal x y=eMulVal y x:=by
  cases x; cases y; simp [eMulVal]
  constructor <;> ring

lemma eMul_assoc (x y z:ℤ × ℤ):eMulVal (eMulVal x y) z=eMulVal x (eMulVal y z):=by
  cases x; cases y; cases z; simp [eMulVal]
  constructor <;> ring

lemma eMul_one (x:ℤ × ℤ):eMulVal x (1, 0)=x:=by
  cases x; simp [eMulVal]

def ePowLin (x:ℤ × ℤ):Nat→ℤ × ℤ
  | 0 => (1, 0)
  | n+1 => eMulVal (ePowLin x n) x

lemma ePowLin_add (x:ℤ × ℤ) (m n:Nat):
    ePowLin x (m+n)=eMulVal (ePowLin x m) (ePowLin x n):=by
  induction n with
  | zero =>
    simp [ePowLin, eMul_one]
  | succ n ih =>
    simp [ePowLin, ih, eMul_assoc]

lemma ePowLin_double (x:ℤ × ℤ) (k:Nat):
    ePowLin x (2*k)=eMulVal (ePowLin x k) (ePowLin x k):=by
  have:2*k=k+k:=by omega
  rw [this, ePowLin_add]

lemma ePowLin_odd (x:ℤ × ℤ) (k:Nat):
    ePowLin x (2*k+1)=eMulVal x (eMulVal (ePowLin x k) (ePowLin x k)):=by
  calc
    ePowLin x (2*k+1) = eMulVal (ePowLin x (2*k)) x := by simp [ePowLin]
    _ = eMulVal (eMulVal (ePowLin x k) (ePowLin x k)) x := by rw [ePowLin_double]
    _ = eMulVal x (eMulVal (ePowLin x k) (ePowLin x k)) := eMul_comm _ _

def ePowBin (fuel:Nat) (x:ℤ × ℤ) (n:Nat):ℤ × ℤ:=
  match fuel with
  | 0 => (1, 0)
  | fuel+1 =>
    if n=0 then (1, 0)
    else
      let half:=ePowBin fuel x (n/2)
      let sq:=eMulVal half half
      if n%2=0 then sq else eMulVal x sq

lemma half_lt (n fuel:Nat) (h:n<2^(fuel+1)):n/2<2^fuel:=by
  have h2:0<2:=by decide
  rw [Nat.div_lt_iff_lt_mul h2]
  have hp:2^(fuel+1)=2^fuel*2:=Nat.pow_succ _ _
  rw [hp] at h
  omega

lemma ePowBin_eq_lin (fuel:Nat) (x:ℤ × ℤ) (n:Nat) (h:n<2^fuel):
    ePowBin fuel x n=ePowLin x n:=by
  induction fuel generalizing n with
  | zero =>
    have:n=0:=by
      have:2^0=1:=by decide
      omega
    subst this
    simp [ePowBin, ePowLin]
  | succ fuel ih =>
    cases n with
    | zero => simp [ePowBin, ePowLin]
    | succ n =>
      have hn:n.succ≠0:=by omega
      simp [ePowBin, hn]
      have hhalf:n.succ/2<2^fuel:=half_lt n.succ fuel h
      have ihh:=ih (n.succ/2) hhalf
      by_cases he:n.succ%2=0
      · simp [he, ihh]
        have hd:n+1=2*((n+1)/2):=by omega
        rw [hd, ePowLin_double]
        have hdiv:(2*((n+1)/2))/2=(n+1)/2:=by omega
        simp [hdiv]
      · have hodd:n.succ%2=1:=by omega
        simp [hodd, ihh]
        have hd:n+1=2*((n+1)/2)+1:=by omega
        rw [hd, ePowLin_odd]
        have hdiv:(2*((n+1)/2)+1)/2=(n+1)/2:=by omega
        simp [hdiv]

def congE (u:ℤ) (x:List ℤ × List ℤ) (y:ℤ × ℤ):Prop:=
  cong u (peval x.1 u) y.1 ∧ cong u (peval x.2 u) y.2

def emul (x y:List ℤ × List ℤ):List ℤ × List ℤ:=
  (reduceAll (psub (pmul x.1 y.1) (pmul x.2 y.2)),
    reduceAll (psub (padd (pmul x.1 y.2) (pmul x.2 y.1)) (pmul x.2 y.2)))

lemma congE_emul {u:ℤ} {x y:List ℤ × List ℤ} {a b:ℤ × ℤ}
    (hx:congE u x a) (hy:congE u y b):
    congE u (emul x y) (eMulVal a b):=by
  rcases hx with ⟨hx1, hx2⟩
  rcases hy with ⟨hy1, hy2⟩
  constructor
  · have hraw:cong u (peval (psub (pmul x.1 y.1) (pmul x.2 y.2)) u)
        (a.1*b.1-a.2*b.2):=by
      have h1:=cong_mul hx1 hy1
      have h2:=cong_mul hx2 hy2
      simpa [peval_psub, peval_pmul] using cong_sub h1 h2
    exact cong_trans (cong_symm (cong_reduce _ u)) hraw
  · have hraw:cong u (peval (psub (padd (pmul x.1 y.2) (pmul x.2 y.1)) (pmul x.2 y.2)) u)
        (a.1*b.2+a.2*b.1-a.2*b.2):=by
      have h1:=cong_mul hx1 hy2
      have h2:=cong_mul hx2 hy1
      have h3:=cong_mul hx2 hy2
      have hadd:=cong_add h1 h2
      simpa [peval_psub, peval_padd, peval_pmul] using cong_sub hadd h3
    exact cong_trans (cong_symm (cong_reduce _ u)) hraw

def epowBin (fuel:Nat) (x:List ℤ × List ℤ) (n:Nat):List ℤ × List ℤ:=
  match fuel with
  | 0 => ([1], [])
  | fuel+1 =>
    if n=0 then ([1], [])
    else
      let half:=epowBin fuel x (n/2)
      let sq:=emul half half
      if n%2=0 then sq else emul x sq

lemma congE_one (u:ℤ):congE u ([1], []) (1, 0):=by
  constructor <;> simp [cong, peval]

lemma congE_epow {u:ℤ} {x:List ℤ × List ℤ} {a:ℤ × ℤ}
    (hx:congE u x a) (fuel n:Nat):
    congE u (epowBin fuel x n) (ePowBin fuel a n):=by
  induction fuel generalizing n with
  | zero =>
    simp [epowBin, ePowBin]
    exact congE_one u
  | succ fuel ih =>
    cases n with
    | zero =>
      simp [epowBin, ePowBin]
      exact congE_one u
    | succ n =>
      have hn:n.succ≠0:=by omega
      simp [epowBin, ePowBin, hn]
      have ihh:=ih (n.succ/2)
      have hsq:=congE_emul ihh ihh
      by_cases he:n.succ%2=0
      · simp [he]
        exact hsq
      · have hodd:n.succ%2=1:=by omega
        simp [hodd]
        exact congE_emul hx hsq

def threePi:List ℤ × List ℤ:=
  ([1,2,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,1,-1],
   [-1,1,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,0,2,-2])

lemma peval_threeA (u:ℤ):peval threePi.1 u=bls156A u:=by
  simp [threePi, peval, bls156A]
  ring

lemma peval_threeB (u:ℤ):peval threePi.2 u=bls156B u:=by
  simp [threePi, peval, bls156B]
  ring

lemma congE_three (u:ℤ):congE u threePi (bls156A u, bls156B u):=by
  constructor
  · exact cong_of_eq (peval_threeA u)
  · exact cong_of_eq (peval_threeB u)

def c26:ℤ:=2541865828329

def enorm (x:List ℤ × List ℤ):List ℤ:=
  reduceAll (padd (psub (pmul x.1 x.1) (pmul x.1 x.2)) (pmul x.2 x.2))

lemma cong_enorm {u:ℤ} {x:List ℤ × List ℤ} {a:ℤ × ℤ}
    (hx:congE u x a):cong u (peval (enorm x) u) (eNormVal a):=by
  rcases hx with ⟨hx1, hx2⟩
  have hraw:cong u (peval (padd (psub (pmul x.1 x.1) (pmul x.1 x.2)) (pmul x.2 x.2)) u)
      (eisensteinNorm a.1 a.2):=by
    have h1:=cong_mul hx1 hx1
    have h2:=cong_mul hx1 hx2
    have h3:=cong_mul hx2 hx2
    have hs:=cong_sub h1 h2
    simpa [peval_padd, peval_psub, peval_pmul, eisensteinNorm, pow_two] using cong_add hs h3
  exact cong_trans (cong_symm (cong_reduce _ u)) hraw

def power26:List ℤ × List ℤ:=epowBin 8 threePi 26

def g1arg:List ℤ × List ℤ:=(psub power26.1 [c26], power26.2)
def g2arg:List ℤ × List ℤ:=(psub power26.1 [c26], psub power26.2 [c26])
def g1rem:List ℤ:=enorm g1arg
def g2rem:List ℤ:=enorm g2arg

theorem bls156_remainders_zero:
    g1rem.all (fun c => c=0)=true ∧ g2rem.all (fun c => c=0)=true:=by
  decide

lemma congE_g1 (u:ℤ):
    congE u g1arg ((ePowLin (bls156A u, bls156B u) 26).1-c26,
      (ePowLin (bls156A u, bls156B u) 26).2):=by
  have hp:=congE_epow (congE_three u) 8 26
  have heq:=ePowBin_eq_lin 8 (bls156A u, bls156B u) 26 (by decide)
  rw [← heq] at *
  rcases hp with ⟨h1, h2⟩
  constructor
  · have hc:cong u (peval [c26] u) c26:=by simp [cong, peval]
    simpa [g1arg, power26, peval_psub] using cong_sub h1 hc
  · simpa [g1arg, power26] using h2

lemma congE_g2 (u:ℤ):
    congE u g2arg ((ePowLin (bls156A u, bls156B u) 26).1-c26,
      (ePowLin (bls156A u, bls156B u) 26).2-c26):=by
  have hp:=congE_epow (congE_three u) 8 26
  have heq:=ePowBin_eq_lin 8 (bls156A u, bls156B u) 26 (by decide)
  rw [← heq] at *
  rcases hp with ⟨h1, h2⟩
  have hc:cong u (peval [c26] u) c26:=by simp [cong, peval]
  constructor
  · simpa [g2arg, power26, peval_psub] using cong_sub h1 hc
  · simpa [g2arg, power26, peval_psub] using cong_sub h2 hc

theorem bls156_g1_fp26_dvd (u:ℤ):
    bls156R u ∣ eisensteinNorm
      ((ePowLin (bls156A u, bls156B u) 26).1-c26)
      ((ePowLin (bls156A u, bls156B u) 26).2):=by
  have hz:peval g1rem u=0:=peval_all_zero _ _ bls156_remainders_zero.1
  have hc:=cong_enorm (congE_g1 u)
  have:cong u (eNormVal ((ePowLin (bls156A u, bls156B u) 26).1-c26,
      (ePowLin (bls156A u, bls156B u) 26).2)) 0:=by
    have h1:=cong_symm hc
    have h2:cong u (peval g1rem u) 0:=cong_of_eq hz
    simpa [g1rem, eNormVal] using cong_trans h1 h2
  simpa [cong, eNormVal] using this

theorem bls156_g2_fp26_dvd (u:ℤ):
    bls156R u ∣ eisensteinNorm
      ((ePowLin (bls156A u, bls156B u) 26).1-c26)
      ((ePowLin (bls156A u, bls156B u) 26).2-c26):=by
  have hz:peval g2rem u=0:=peval_all_zero _ _ bls156_remainders_zero.2
  have hc:=cong_enorm (congE_g2 u)
  have:cong u (eNormVal ((ePowLin (bls156A u, bls156B u) 26).1-c26,
      (ePowLin (bls156A u, bls156B u) 26).2-c26)) 0:=by
    have h1:=cong_symm hc
    have h2:cong u (peval g2rem u) 0:=cong_of_eq hz
    simpa [g2rem, eNormVal] using cong_trans h1 h2
  simpa [cong, eNormVal] using this
