import Mathlib
open WeierstrassCurve
open WeierstrassCurve.Affine
open Point
lemma z0 {p:ℕ} [_hp:Fact p.Prime] : padicValRat p 0=0:=padicValRat.zero
lemma z1 {p:ℕ} [_hp:Fact p.Prime] : padicValRat p 1=0:=padicValRat.one
lemma zp {p:ℕ} [_hp:Fact p.Prime] (q:ℚ) {k:ℕ} : padicValRat p (q^k)=k*padicValRat p q:=padicValRat.pow q
lemma zm {p:ℕ} [_hp:Fact p.Prime] {q r:ℚ} (hq:q≠0) (hr:r≠0) : padicValRat p (q*r)=padicValRat p q+padicValRat p r:=padicValRat.mul hq hr
lemma zd {p:ℕ} [_hp:Fact p.Prime] {q r:ℚ} (hq:q≠0) (hr:r≠0) : padicValRat p (q/r)=padicValRat p q-padicValRat p r:=padicValRat.div hq hr
namespace ECDLP.NagellLutz
def S (a b:ℤ):WeierstrassCurve.Affine ℚ where
 a₁:=0
 a₂:=0
 a₃:=0
 a₄:=(a:ℚ)
 a₆:=(b:ℚ)
@[simp] lemma shortAffine_a1 (a b:ℤ):(S a b).a₁=0:=rfl
@[simp] lemma shortAffine_a2 (a b:ℤ):(S a b).a₂=0:=rfl
@[simp] lemma shortAffine_a3 (a b:ℤ):(S a b).a₃=0:=rfl
@[simp] lemma shortAffine_a4 (a b:ℤ):(S a b).a₄=(a:ℚ):=rfl
@[simp] lemma shortAffine_a6 (a b:ℤ):(S a b).a₆=(b:ℚ):=rfl
lemma aF (a b:ℤ) (x y:ℚ):
  (S a b).negY x y=-y:=by
 simp[negY,S]
lemma au {a b:ℤ} {x y:ℚ}
  (h:(S a b).Nonsingular x y):
  y^2=x^3+(a:ℚ)*x+(b:ℚ):=by
 have ad:(S a b).Equation x y:=h.1
 rw[equation_iff] at ad
 simp only[S] at ad
 linear_combination ad
theorem dQ (a b x:ℤ):
  (3*x^2+4*a)*(3*x^2+a)^2-
    27*(x^3+a*x-b)*(x^3+a*x+b)=
   4*a^3+27*b^2:=by
 ring
lemma dR (a b:ℤ) (x y:ℚ) (hy:y≠0):
  (S a b).addX x x ((S a b).slope x x y y)=
   ((3*x^2+(a:ℚ))^2-8*x*y^2)/(4*y^2):=by
 have aq:y≠(S a b).negY x y:=by
  rw[aF]
  intro h
  exact hy (by linarith)
 rw[slope_of_Y_ne rfl aq]
 simp[addX,S]
 field_simp[hy]
 ring
lemma dS (a b:ℤ) {x y:ℚ}
  (J:y^2=x^3+(a:ℚ)*x+(b:ℚ)) (hy:y≠0):
  (S a b).addX x x ((S a b).slope x x y y)=
   (x^4-2*(a:ℚ)*x^2-8*(b:ℚ)*x+(a:ℚ)^2)/
    (4*y^2):=by
 rw[dR a b x y hy]
 congr 1
 rw[J]
 ring
lemma dT
  (a b X Y X2:ℤ) (hY:Y≠0)
  (J:(Y:ℚ)^2=(X:ℚ)^3+(a:ℚ)*(X:ℚ)+(b:ℚ))
  (a5:(S a b).addX (X:ℚ) (X:ℚ)
    ((S a b).slope (X:ℚ) (X:ℚ) (Y:ℚ) (Y:ℚ))=
   (X2:ℚ)):
  Y^2∣4*a^3+27*b^2:=by
 have aH:(Y:ℚ)≠0:=by exact_mod_cast hY
 have hx:=dS a b J aH
 rw[a5] at hx
 let k:ℤ:=4*(3*X^2+4*a)*(X2+2*X)-27*(Y^2-2*b)
 refine ⟨k,?_⟩
 apply Int.cast_injective (α:=ℚ)
 push_cast
 have di:(Y:ℚ)^2≠0:=pow_ne_zero 2 aH
 have bP:(X2:ℚ)*(4*(Y:ℚ)^2)=
   (X:ℚ)^4-2*(a:ℚ)*(X:ℚ)^2-8*(b:ℚ)*(X:ℚ)+(a:ℚ)^2:=by
  field_simp[aH] at hx
  linarith
 have hm:((3*(X:ℚ)^2+(a:ℚ))^2)=
   4*(Y:ℚ)^2*((X2:ℚ)+2*(X:ℚ)):=by
  have h4:4*(Y:ℚ)^2*(X2:ℚ)=
    (X:ℚ)^4-2*(a:ℚ)*(X:ℚ)^2-8*(b:ℚ)*(X:ℚ)+
     (a:ℚ)^2:=by linarith[bP]
  rw[show 4*(Y:ℚ)^2*((X2:ℚ)+2*(X:ℚ))=
    4*(Y:ℚ)^2*(X2:ℚ)+8*(Y:ℚ)^2*(X:ℚ) by ring,h4]
  have ek:(3*(X:ℚ)^2+(a:ℚ))^2-
    ((X:ℚ)^4-2*(a:ℚ)*(X:ℚ)^2-8*(b:ℚ)*(X:ℚ)+
     (a:ℚ)^2+8*(Y:ℚ)^2*(X:ℚ))=
   -8*(X:ℚ)*((Y:ℚ)^2-((X:ℚ)^3+(a:ℚ)*(X:ℚ)+(b:ℚ))):=by
   ring
  have hz:-8*(X:ℚ)*
    ((Y:ℚ)^2-((X:ℚ)^3+(a:ℚ)*(X:ℚ)+(b:ℚ)))=0:=by
   rw[J];ring
  linarith[ek,hz]
 have el:((4*a^3+27*b^2:ℤ):ℚ)=
   ((3*(X:ℚ)^2+4*(a:ℚ))*
     ((3*(X:ℚ)^2+(a:ℚ))^2)-
    27*((X:ℚ)^3+(a:ℚ)*(X:ℚ)-(b:ℚ))*
     ((X:ℚ)^3+(a:ℚ)*(X:ℚ)+(b:ℚ))):=by
  have em:=dQ a b X
  have dj:(((4*a^3+27*b^2:ℤ):ℚ))=
    (((3*X^2+4*a)*(3*X^2+a)^2-
     27*(X^3+a*X-b)*(X^3+a*X+b):ℤ):ℚ):=by
   exact_mod_cast em.symm
  push_cast at dj ⊢
  exact dj
 have av:((X:ℚ)^3+(a:ℚ)*(X:ℚ)-(b:ℚ))*
   ((X:ℚ)^3+(a:ℚ)*(X:ℚ)+(b:ℚ))=
   (Y:ℚ)^2*((Y:ℚ)^2-2*(b:ℚ)):=by
  rw[J];ring
 have htarget:(Y:ℚ)^2*((k:ℤ):ℚ)=
   (4*a^3+27*b^2:ℤ):=by
  rw[el]
  dsimp[k]
  push_cast
  have bQ:(Y:ℚ)^2*
    (4*(3*(X:ℚ)^2+4*(a:ℚ))*((X2:ℚ)+2*(X:ℚ))-
     27*((Y:ℚ)^2-2*(b:ℚ)))=
    (3*(X:ℚ)^2+4*(a:ℚ))*
      (4*(Y:ℚ)^2*((X2:ℚ)+2*(X:ℚ)))-
     27*((Y:ℚ)^2*((Y:ℚ)^2-2*(b:ℚ))):=by ring
  rw[bQ,←hm,←av]
  ring
 linarith
theorem dU (a b X Y X2 Y2:ℤ)
  (bw:(S a b).Nonsingular (X:ℚ) (Y:ℚ))
  (di:(S a b).Nonsingular (X2:ℚ) (Y2:ℚ))
  (a5:some (X:ℚ) (Y:ℚ) bw+
    some (X:ℚ) (Y:ℚ) bw=
   some (X2:ℚ) (Y2:ℚ) di):
  Y=0∨Y^2∣4*a^3+27*b^2:=by
 by_cases hY:Y=0
 ·exact Or.inl hY
 ·right
  have aH:(Y:ℚ)≠0:=by exact_mod_cast hY
  have J:=au bw
  have en:(Y:ℚ)≠(S a b).negY (X:ℚ) (Y:ℚ):=by
   rw[aF]
   intro h
   apply aH
   linarith
  have an:=add_self_of_Y_ne (W:=S a b)
   (x₁:=(X:ℚ)) (y₁:=(Y:ℚ)) (h₁:=bw) en
  rw[a5] at an
  have eo:(S a b).addX (X:ℚ) (X:ℚ)
    ((S a b).slope (X:ℚ) (X:ℚ) (Y:ℚ) (Y:ℚ))=
    (X2:ℚ):=by
   have ep:=congrArg (fun P:(S a b).Point=>
    match P with
    | .zero=>(0:ℚ)
    | .some x _ _=>x) an
   simpa using ep.symm
  exact dT a b X Y X2 hY J eo
lemma aT (p:ℕ) (z:ℤ):0≤padicValRat p (z:ℚ):=by
 rw[padicValRat.of_int]
 exact_mod_cast Nat.zero_le (padicValInt p z)
variable {p:ℕ}[hp:Fact p.Prime]
lemma cV {q r:ℚ} (hq:q≠0)
  (h:padicValRat p q<padicValRat p r):
  padicValRat p (q+r)=padicValRat p q:=by
 by_cases hr:r=0
 ·subst r;simp
 ·by_cases f:q+r=0
  ·have ay:r=-q:=by linarith
   rw[ay,padicValRat.neg] at h
   exact absurd h (lt_irrefl _)
  ·exact padicValRat.add_eq_of_lt f hq hr h
lemma cW {q r:ℚ} (hq:0≤padicValRat p q)
  (hr:0≤padicValRat p r):0≤padicValRat p (q+r):=by
 by_cases f:q+r=0
 ·rw[f,z0]
 ·have bR:=padicValRat.min_le_padicValRat_add (p:=p) f
  have bx:0≤ min (padicValRat p q) (padicValRat p r):=le_min hq hr
  exact le_trans bx bR
lemma dV (a b:ℤ) {x:ℚ}
  (j:padicValRat p x<0):
  padicValRat p (x^3+(a:ℚ)*x+(b:ℚ))=
   3*padicValRat p x:=by
 have aj:x≠0:=by
  intro hx;rw[hx,z0] at j;exact lt_irrefl _ j
 have dk:padicValRat p (x^3)=3*padicValRat p x:=by
  rw[zp];ring
 have eq:3*padicValRat p x<padicValRat p ((a:ℚ)*x):=by
  by_cases ha:a=0
  ·subst a
   simp only[Int.cast_zero,zero_mul,z0]
   linarith[j]
  ·have bS:(a:ℚ)≠0:=by exact_mod_cast ha
   rw[zm bS aj]
   have dl:=aT p a
   have:3*padicValRat p x<padicValRat p x:=by linarith[j]
   linarith[dl]
 have er:3*padicValRat p x<padicValRat p (b:ℚ):=by
  have hvb:=aT p b
  linarith[j]
 have es:3*padicValRat p x<
   padicValRat p ((a:ℚ)*x+(b:ℚ)):=by
  by_cases f:(a:ℚ)*x+(b:ℚ)=0
  ·rw[f,z0];linarith[j]
  ·have bR:=padicValRat.min_le_padicValRat_add (p:=p) f
   exact lt_of_lt_of_le (lt_min eq er) bR
 have bT:x^3+(a:ℚ)*x+(b:ℚ)=
   x^3+((a:ℚ)*x+(b:ℚ)):=by ring
 rw[bT]
 have ak:x^3≠0:=pow_ne_zero 3 aj
 have et:padicValRat p (x^3)<
   padicValRat p ((a:ℚ)*x+(b:ℚ)):=by
  simpa[dk] using es
 rw[cV ak et]
 exact dk
lemma dW (a b:ℤ) {x:ℚ}
  (j:0≤padicValRat p x):
  0≤padicValRat p (x^3+(a:ℚ)*x+(b:ℚ)):=by
 have h1:0≤padicValRat p (x^3):=by
  rw[zp];positivity
 have h2:0≤padicValRat p ((a:ℚ)*x):=by
  by_cases ha:a=0
  ·subst a;simp
  ·have bS:(a:ℚ)≠0:=by exact_mod_cast ha
   by_cases aj:x=0
   ·subst x;simp
   ·rw[zm bS aj]
    have dl:=aT p a
    linarith
 have h3:0≤padicValRat p ((b:ℚ)):=aT p b
 have eu:=cW h1 h2
 have bT:x^3+(a:ℚ)*x+(b:ℚ)=
   (x^3+(a:ℚ)*x)+(b:ℚ):=by ring
 rw[bT]
 exact cW eu h3
theorem a2 (a b:ℤ) {x y:ℚ}
  (J:y^2=x^3+(a:ℚ)*x+(b:ℚ)):
  (padicValRat p x<0∧padicValRat p y<0∧
   ∃ r:ℤ,0<r∧padicValRat p x=-(2*r)∧
    padicValRat p y=-(3*r))∨
  (0≤padicValRat p x∧0≤padicValRat p y):=by
 by_cases hx:padicValRat p x<0
 ·left
  have bU:=dV (p:=p) a b hx
  have bV:padicValRat p (y^2)=padicValRat p (x^3+(a:ℚ)*x+(b:ℚ)):=by
   rw[J]
  have ar:y≠0:=by
   intro o
   subst y
   simp only[ne_eq,OfNat.ofNat_ne_zero,not_false_eq_true,zero_pow,
    z0] at bV
   rw[bU] at bV
   linarith[hx]
  have bW:padicValRat p (y^2)=2*padicValRat p y:=by
   rw[zp];ring
  have ad:2*padicValRat p y=3*padicValRat p x:=by
   rw[bW] at bV;linarith
  have ev:padicValRat p y<0:=by nlinarith[hx,ad]
  refine ⟨hx,ev,?_⟩
  let A:ℤ:=-padicValRat p x
  let B:ℤ:=-padicValRat p y
  have dm:2*B=3*A:=by dsimp[A,B];linarith
  have bX:(2:ℤ)∣3*A:=⟨B,by linarith[dm]⟩
  have ew:IsCoprime (2:ℤ) 3:=⟨-1,1,by norm_num⟩
  have ez:(2:ℤ)∣A:=ew.dvd_of_dvd_mul_left bX
  obtain ⟨r,hr⟩:=ez
  have dn:padicValRat p x=-(2*r):=by
   have:A=2*r:=hr
   dsimp[A] at this
   linarith[this]
  refine ⟨r,?_,dn,?_⟩
  ·have:padicValRat p x=-(2*r):=dn
   linarith[hx,this]
  ·have hB:B=3*r:=by linarith[dm,hr]
   dsimp[B] at hB
   linarith[hB]
 ·right
  push Not at hx
  have bU:=dW (p:=p) a b hx
  by_cases o:y=0
  ·rw[o,z0]
   exact ⟨hx,le_refl 0⟩
  ·have bW:padicValRat p (y^2)=2*padicValRat p y:=by
    rw[zp];ring
   have dp:padicValRat p (y^2)=
     padicValRat p (x^3+(a:ℚ)*x+(b:ℚ)):=by
    rw[J]
   rw[bW] at dp
   have:0≤2*padicValRat p y:=by linarith[bU,dp]
   exact ⟨hx,by linarith⟩
variable {p:ℕ}[hp:Fact p.Prime]
omit hp in
lemma cZ (U:p.Prime) {q:ℚ}
  (hq:padicValRat p q<0):
  padicValRat p q=-(q.den.factorization p:ℤ):=by
 rw[padicValRat.multiplicity_sub_multiplicity]
 rcases Rat.num_or_den_zero_padicVal q U with a6 | a7
 ·have a8:multiplicity (p:ℤ) q.num=0:=by
   rw[←padicValInt.of_ne_one_ne_zero,a6]
  rw[a8,Nat.factorization_def _ U]
  simp
 ·exfalso
  have bx:0≤padicValRat p q:=by
   rw[padicValRat.multiplicity_sub_multiplicity,a7]
   simp
  linarith
omit hp in
lemma bM (U:p.Prime) {q:ℚ}
  (hq:0≤padicValRat p q):
  q.den.factorization p=0:=by
 rw[Nat.factorization_def _ U]
 rcases Rat.num_or_den_zero_padicVal q U with a6 | a7
 ·have a8:multiplicity (p:ℤ) q.num=0:=by
   rw[←padicValInt.of_ne_one_ne_zero,a6]
  have aX:=padicValRat.multiplicity_sub_multiplicity (p:=p) (q:=q)
  rw[a8] at aX
  have hq':0≤-(multiplicity p q.den:ℤ):=by
   simpa[aX] using hq
  have eA:(multiplicity p q.den:ℤ)≤0:=by linarith
  exact_mod_cast le_antisymm eA (Nat.cast_nonneg _)
 ·exact a7
theorem hZ (a b:ℤ) {x y:ℚ}
  (J:y^2=x^3+(a:ℚ)*x+(b:ℚ)):
  ∃ u:ℕ,0<u∧x.den=u^2∧y.den=u^3:=by
 let ex:ℕ→ℕ:=fun p=>x.den.factorization p
 let ey:ℕ→ℕ:=fun p=>y.den.factorization p
 have v:∀ p:ℕ,p.Prime→
   Even (ex p)∧ey p=3*(ex p/2):=by
  intro p U
  have:Fact p.Prime:=⟨U⟩
  rcases a2 (p:=p) a b J with
   ⟨j,bY,r,aI,dq,dr⟩ | ⟨j,bY⟩
  ·have eB:=cZ (p:=p) U j
   have eC:=cZ (p:=p) U bY
   have eD:(ex p:ℤ)=2*r:=by
    have:=dq;rw[eB] at this;dsimp[ex];linarith
   have eE:(ey p:ℤ)=3*r:=by
    have:=dr;rw[eC] at this;dsimp[ey];linarith
   let k:ℕ:=r.toNat
   have hk:(k:ℤ)=r:=Int.toNat_of_nonneg (le_of_lt aI)
   have ds:ex p=2*k:=by
    apply Nat.cast_injective (R:=ℤ)
    rw[Nat.cast_mul,Nat.cast_ofNat,hk]
    exact eD
   have eF:ey p=3*k:=by
    apply Nat.cast_injective (R:=ℤ)
    rw[Nat.cast_mul,Nat.cast_ofNat,hk]
    exact eE
   refine ⟨?_,?_⟩
   ·rw[ds]
    exact ⟨k,by ring⟩
   ·rw[ds,eF]
    have:2*k/2=k:=by omega
    rw[this]
  ·have aj:=bM (p:=p) U j
   have o:=bM (p:=p) U bY
   dsimp[ex,ey]
   rw[aj,o]
   exact ⟨⟨0,by ring⟩,by ring⟩
 have eG:∀ p,p.Prime→Even (x.den.factorization p):=fun p U=>
  (v p U).1
 obtain ⟨u,bZ⟩:=(Nat.isSquare_iff_even_factorization (n:=x.den)).mpr eG
 have hxden_pos:0<x.den:=Rat.den_pos x
 have dt:0<u:=by
  by_contra hnonpos
  have bz:u=0:=by omega
  rw[bz,mul_zero] at bZ
  omega
 refine ⟨u,dt,?_,?_⟩
 ·
  rw[bZ];ring
 ·
  have eH:∀ p,p.Prime→u.factorization p=
    x.den.factorization p/2:=by
   intro p U
   have b0:(u^2).factorization p=x.den.factorization p:=by
    rw[bZ,pow_two]
   rw[Nat.factorization_pow] at b0
   simp only[Finsupp.smul_apply,smul_eq_mul] at b0
   rcases(v p U).1 with ⟨k,hk⟩
   have du:x.den.factorization p=k+k:=by simpa[ex] using hk
   rw[du] at b0
   have h2:u.factorization p=k:=by omega
   have b1:(x.den.factorization p)/2=k:=by
    rw[du];omega
   rw[h2,b1]
  have eI:(u^3).factorization=y.den.factorization:=by
   ext p
   by_cases U:p.Prime
   ·rw[Nat.factorization_pow]
    simp only[Finsupp.smul_apply,smul_eq_mul]
    rw[eH p U]
    have eJ:=(v p U).2
    have:=eJ.symm
    simpa[ex,ey] using this
   ·rw[Nat.factorization_eq_zero_of_not_prime _ U]
    rw[Nat.factorization_eq_zero_of_not_prime y.den U]
  have eK:u≠0:=Nat.ne_of_gt dt
  have eL:u^3≠0:=pow_ne_zero 3 eK
  have ar:y.den≠0:=Rat.den_ne_zero y
  exact(Nat.factorization_inj eL ar eI).symm

def aa (t s:ℚ):ℚ:=t/s
def al (_t s:ℚ):ℚ:=1/s
noncomputable def aU (t1 s1 t2 s2:ℚ):ℚ:=
 (al t2 s2-al t1 s1)/(aa t2 s2-aa t1 s1)
noncomputable def cX (t1 s1 t2 s2:ℚ):ℚ:=
 let lam:=aU t1 s1 t2 s2
 lam^2-aa t1 s1-aa t2 s2
noncomputable def g (t1 s1 t2 s2:ℚ):ℚ:=
 aU t1 s1 t2 s2*(aa t1 s1-cX t1 s1 t2 s2)-al t1 s1
noncomputable def aV (t s a:ℚ):ℚ:=
 (3*aa t s^2+a)/(2*al t s)
noncomputable def dX (t s a:ℚ):ℚ:=
 aV t s a^2-2*aa t s
noncomputable def G (t s a:ℚ):ℚ:=
 aV t s a*(aa t s-dX t s a)-al t s
def ac (a b t1 s1 t2 s2:ℚ):ℚ:=
 (t1-t2)^3+a*(t1-t2)*(s1-s2)^2+b*(s1-s2)^3
def aw (a b t1 s1 t2 s2:ℚ):ℚ:=
-((s1-s2)*(s1*t2-s2*t1)*
  (2*a*(t1-t2)+3*b*(s1-s2)))
def ai (a _b t s:ℚ):ℚ:=
 a^3*s^6+9*a^2*s^4*t^2-12*a*s^3*t+
  27*a*s^2*t^4+8*s^2-36*s*t^3+27*t^6
def ax (a _b t s:ℚ):ℚ:=
-2*(a*s^2+3*t^2)*
  (a^2*s^4*t+a*s^3+6*a*s^2*t^3-
   9*s*t^2+9*t^5)
lemma bs (a b:ℤ) {x y:ℚ}
  (J:y^2=x^3+(a:ℚ)*x+(b:ℚ)) (hy:y≠0):
  1/y=(x/y)^3+(a:ℚ)*(x/y)*(1/y)^2+
   (b:ℚ)*(1/y)^3:=by
 field_simp[hy]
 nlinarith[J]
lemma c0 (a b:ℤ) {x1 y1 x2 y2:ℚ}
  (V:y1≠0) (ae:y2≠0) (hx:x1≠x2):
  aU (x1/y1) (1/y1) (x2/y2) (1/y2)=
   (S a b).slope x1 x2 y1 y2:=by
 rw[slope_of_X_ne hx]
 unfold aU aa al
 field_simp[V,ae]
 ring
lemma dZ (a b:ℤ) {x1 y1 x2 y2:ℚ}
  (V:y1≠0) (ae:y2≠0) (hx:x1≠x2):
  cX (x1/y1) (1/y1) (x2/y2) (1/y2)=
   (S a b).addX x1 x2 ((S a b).slope x1 x2 y1 y2):=by
 unfold cX aa
 rw[←c0 a b V ae hx]
 simp only[addX,S]
 have az:(x1/y1)/(1/y1)=x1:=by field_simp[V]
 have bA:(x2/y2)/(1/y2)=x2:=by field_simp[ae]
 rw[az,bA]
 ring
lemma d0 (a b:ℤ) {x1 y1 x2 y2:ℚ}
  (V:y1≠0) (ae:y2≠0) (hx:x1≠x2):
  g (x1/y1) (1/y1) (x2/y2) (1/y2)=
   (S a b).addY x1 x2 y1 ((S a b).slope x1 x2 y1 y2):=by
 unfold g cX aa al
 rw[←c0 a b V ae hx]
 have az:(x1/y1)/(1/y1)=x1:=by field_simp[V]
 have bA:(x2/y2)/(1/y2)=x2:=by field_simp[ae]
 have eM:1/(1/y1)=y1:=by field_simp[V]
 rw[az,bA,eM]
 simp only[addY,negAddY,
  negY,addX,S]
 ring
set_option maxHeartbeats 1000000 in
lemma c1 (a b t1 s1 t2 s2:ℚ) (af:s1≠0) (I:s2≠0)
  (h1:s1=t1^3+a*t1*s1^2+b*s1^3)
  (h2:s2=t2^3+a*t2*s2^2+b*s2^3)
  (hB:s1*t2-s2*t1≠0):
  s1*s2*ac a b t1 s1 t2 s2=
   (s1*t2-s2*t1)^3*g t1 s1 t2 s2:=by
 unfold g cX aU aa al ac
 have hX:t2/s2-t1/s1≠0:=by
  intro h
  apply hB
  field_simp[af,I] at h
  linarith[h]
 field_simp[af,I,hB,hX]
 ring_nf at h1 h2 ⊢
 linear_combination-(s1^2*s2^2-2*s1*s2^3+s2^4)*h1-(-s1^4+2*s1^3*s2-s1^2*s2^2)*h2
set_option maxHeartbeats 1000000 in
lemma d1 (a b t1 s1 t2 s2:ℚ) (af:s1≠0) (I:s2≠0)
  (h1:s1=t1^3+a*t1*s1^2+b*s1^3)
  (h2:s2=t2^3+a*t2*s2^2+b*s2^3)
  (hB:s1*t2-s2*t1≠0):
  cX t1 s1 t2 s2*(s1*t2-s2*t1)^3=
   s1*s2*(ac a b t1 s1 t2 s2*(t1+t2)+
    aw a b t1 s1 t2 s2):=by
 unfold cX aU aa al ac aw
 have hX:t2/s2-t1/s1≠0:=by
  intro h
  apply hB
  field_simp[af,I] at h
  linarith[h]
 field_simp[af,I,hB,hX]
 ring_nf at h1 h2 ⊢
 linear_combination-(-s1^2*s2^2*t1+2*s1^2*s2^2*t2-2*s1*s2^3*t2+s2^4*t1)*h1-(-s1^4*t2+2*s1^3*s2*t1-2*s1^2*s2^2*t1+s1^2*s2^2*t2)*h2
lemma d2 (a b t s:ℚ) (hs:s≠0):
  ai a b t s=-8*s^3*G t s a:=by
 unfold ai G dX aV aa al
 field_simp[hs]
 ring
lemma d3 (a b t s:ℚ) (hs:s≠0):
 -8*s^3*dX t s a+16*s^3*t*G t s a=
   ax a b t s:=by
 unfold ax G dX aV aa al
 field_simp[hs]
 ring
lemma c2 (a b:ℤ) {x y:ℚ} (hy:y≠0):
  aV (x/y) (1/y) (a:ℚ)=
   (S a b).slope x x y y:=by
 have o:y≠0:=hy
 have aq:y≠(S a b).negY x y:=by
  rw[aF]
  intro h;apply o;linarith
 rw[slope_of_Y_ne rfl aq]
 unfold aV aa al
 have az:(x/y)/(1/y)=x:=by field_simp[hy]
 have V:1/(1/y)=y:=by field_simp[hy]
 rw[az,V]
 simp[negY,S]
 field_simp[hy]
 ring
lemma d4 (a b:ℤ) {x y:ℚ} (hy:y≠0):
  dX (x/y) (1/y) (a:ℚ)=
   (S a b).addX x x ((S a b).slope x x y y):=by
 unfold dX
 rw[←c2 a b hy]
 have az:(x/y)/(1/y)=x:=by field_simp[hy]
 simp only[aa,addX,S]
 rw[az]
 ring
lemma d5 (a b:ℤ) {x y:ℚ} (hy:y≠0):
  G (x/y) (1/y) (a:ℚ)=
   (S a b).addY x x y ((S a b).slope x x y y):=by
 unfold G
 rw[←c2 a b hy]
 have az:(x/y)/(1/y)=x:=by field_simp[hy]
 have V:1/(1/y)=y:=by field_simp[hy]
 simp only[aa,al,dX,addY,
  negAddY,negY,
  addX,S]
 rw[az,V]
 ring
def C (p:ℕ) (m:ℤ) (q:ℚ):Prop:=
 q=0∨m≤padicValRat p q
variable (p:ℕ)[hp:Fact p.Prime]

omit hp in
lemma aW {m:ℤ} {q:ℚ} (h:m≤padicValRat p q):
  C p m q:=Or.inr h
omit hp in
lemma Z {m n:ℤ} {q:ℚ} (eN:m≤n) (h:C p n q):
  C p m q:=by
 rcases h with h0 | F
 ·exact Or.inl h0
 ·exact Or.inr (le_trans eN F)
omit hp in
lemma aG {m:ℤ} {q r:ℚ} (hq:C p m q) (eO:q=r):
  C p m r:=by
 rwa[eO] at hq
lemma H {m:ℤ} {q r:ℚ} (hq:C p m q) (hr:C p m r):
  C p m (q+r):=by
 by_cases f:q+r=0
 ·exact Or.inl f
 ·rcases hq with ak | dv
  ·subst q;simpa using hr
  ·rcases hr with aJ | eP
   ·subst r
    simpa using (show C p m q from Or.inr dv)
   ·exact Or.inr (le_trans (le_min dv eP)
     (padicValRat.min_le_padicValRat_add f))
omit hp in
lemma c3 {m:ℤ} {q:ℚ} (hq:C p m q):
  C p m (-q):=by
 rcases hq with h0 | F
 ·rw[h0,_root_.neg_zero];exact Or.inl rfl
 ·exact Or.inr (by simpa using F)
lemma c4 {m:ℤ} {q r:ℚ} (hq:C p m q) (hr:C p m r):
  C p m (q-r):=by
 rw[sub_eq_add_neg]
 exact H p hq (c3 p hr)
lemma c5 {m:ℤ} (z:ℤ) {q:ℚ} (hq:C p m q):
  C p m ((z:ℚ)*q):=by
 unfold C
 by_cases hz:z=0
 ·subst z;simp
 ·by_cases ak:q=0
  ·subst q;simp
  ·rcases hq with h0 | F
   ·exact absurd h0 ak
   ·right
    rw[zm (by exact_mod_cast hz) ak]
    exact le_trans F (le_add_of_nonneg_left (aT p z))
lemma bN {m:ℤ} {q:ℚ} (hq:C p m q) (k:ℕ):
  C p ((k:ℤ)*m) (q^k):=by
 unfold C
 by_cases ak:q=0
 ·subst q
  rcases Nat.eq_zero_or_pos k with hk | hk
  ·subst k;simp
  ·left;exact zero_pow (Nat.ne_of_gt hk)
 ·rcases hq with h0 | F
  ·exact absurd h0 ak
  ·right
   rw[zp]
   nlinarith[F,Nat.cast_nonneg (α:=ℤ) k]
lemma i {d:ℤ} {q:ℚ} (hd:padicValRat p q=d) (k:ℕ):
  C p ((k:ℤ)*d) (q^k):=by
 unfold C
 right
 rw[zp,hd]
lemma c6 {q r:ℚ} (hq:q≠0) {m:ℤ}
  (a9:padicValRat p q< m) (hr:C p m r):
  padicValRat p (q+r)=padicValRat p q:=by
 by_cases aJ:r=0
 ·rw[aJ,add_zero]
 ·rcases hr with h0 | F
  ·exact absurd h0 aJ
  ·by_cases f:q+r=0
   ·have ay:r=-q:=by linarith
    rw[ay,padicValRat.neg] at F
    linarith
   ·exact padicValRat.add_eq_of_lt f hq aJ (lt_of_lt_of_le a9 F)
lemma bt {num den:ℚ} {m d:ℤ} (a7:den≠0)
  (eQ:padicValRat p den=d) (a6:C p m num):
  C p (m-d) (num/den):=by
 unfold C
 by_cases dw:num=0
 ·subst num;simp
 ·rcases a6 with h0 | F
  ·exact absurd h0 dw
  ·right
   rw[zd dw a7,eQ]
   linarith
variable (p:ℕ)[hp:Fact p.Prime]
lemma E {m n:ℤ} {q r:ℚ} (hq:C p m q) (hr:C p n r):
  C p (m+n) (q*r):=by
 unfold C at hq hr ⊢
 by_cases ak:q=0
 ·subst q;left;simp
 ·by_cases aJ:r=0
  ·subst r;left;simp
  ·rcases hq with h0 | F
   ·exact absurd h0 ak
   ·rcases hr with h0 | hge2
    ·exact absurd h0 aJ
    ·right
     rw[zm ak aJ]
     linarith
lemma d6 {m:ℤ} {q u:ℚ} (bz:u≠0)
  (eR:padicValRat p u=0) (h:C p m (q*u)):
  C p m q:=by
 by_cases ak:q=0
 ·exact Or.inl ak
 ·rcases h with h0 | F
  ·rcases mul_eq_zero.mp h0 with hq | hu
   ·exact absurd hq ak
   ·exact absurd hu bz
  ·rw[zm ak bz,eR] at F
   exact Or.inr (by simpa using F)
lemma c7 {X:ℚ} {m:ℤ} (hm:0< m) (hX:C p m X):
  1-X≠0∧padicValRat p (1-X)=0:=by
 have bB:padicValRat p (1:ℚ)=0:=z1
 by_cases eS:X=0
 ·subst X;simp[bB]
 ·have b2:0<padicValRat p X:=by
   rcases hX with h0 | F
   ·exact absurd h0 eS
   ·linarith
  have aq:1-X≠0:=by
   intro h
   have:X=1:=by linarith
   rw[this,z1] at b2
   exact lt_irrefl _ b2
  refine ⟨aq,?_⟩
  rw[sub_eq_add_neg]
  have ay:padicValRat p (-X)=padicValRat p X:=padicValRat.neg X
  rw[cV (r:=-X) one_ne_zero ?_]
  ·exact bB
  ·rw[ay,bB];exact b2
omit hp in
lemma c {m d:ℤ} {q:ℚ}
  (hv:padicValRat p q=d) (hmd:m≤d):C p m q:=
 Or.inr (by linarith)
lemma ag (p:ℕ) (z:ℤ):C p 0 (z:ℚ):=by
 unfold C
 right
 exact aT p z
lemma a3 (a b:ℤ) (p:ℕ)[Fact p.Prime]
  {x y:ℚ} (J:y^2=x^3+(a:ℚ)*x+(b:ℚ))
  (j:padicValRat p x<0):
  ∃ r:ℤ,0<r∧y≠0∧x≠0∧
   padicValRat p (x/y)=r∧
   padicValRat p (1/y)=3*r∧
   (1/y=(x/y)^3+(a:ℚ)*(x/y)*(1/y)^2+
    (b:ℚ)*(1/y)^3)∧
   C p (7*r) (1/y-(x/y)^3):=by
 rcases a2 (p:=p) a b J with
  ⟨b3,b4,r,aI,dq,dr⟩ | ⟨b3,b4⟩
 ·have aj:x≠0:=by
   intro aj;rw[aj,z0] at b3;exact lt_irrefl _ b3
  have o:y≠0:=by
   intro o;rw[o,z0] at b4;exact lt_irrefl _ b4
  let t:ℚ:=x/y
  let s:ℚ:=1/y
  have aA:padicValRat p t=r:=by
   dsimp[t]
   rw[zd aj o]
   linarith
  have aK:padicValRat p s=3*r:=by
   dsimp[s]
   rw[zd one_ne_zero o]
   simp only[z1]
   linarith
  have v:s=t^3+(a:ℚ)*t*s^2+(b:ℚ)*s^3:=by
   dsimp[t,s]
   exact bs a b J o
  refine ⟨r,aI,o,aj,?_,?_,?_,?_⟩
  ·simpa[t] using aA
  ·simpa[s] using aK
  ·simpa[t,s] using v
  ·
   have b5:s-t^3=(a:ℚ)*t*s^2+(b:ℚ)*s^3:=by
    linear_combination v
   rw[show 1/y-(x/y)^3=s-t^3 by dsimp[t,s]]
   rw[b5]
   have eT:C p (6*r) (s^2):=by
    have:=bN p (m:=3*r) (q:=s)
     (c p aK (le_refl _)) 2
    convert this using 1
    ·ring
   have eU:C p (9*r) (s^3):=by
    have:=bN p (m:=3*r) (q:=s)
     (c p aK (le_refl _)) 3
    convert this using 1
    ·ring
   have eV:C p r t:=
    c p aA (le_refl _)
   have eW:C p (7*r)
     ((a:ℚ)*(t*(s^2))):=by
    have ha:=ag p a
    have b6:=E p eV eT
    have eX:C p (7*r) (t*s^2):=by
     convert b6 using 1;ring
    have:=E p ha eX
    convert this using 1;ring
   have eY:C p (7*r) ((b:ℚ)*s^3):=by
    have hb:=ag p b
    have eZ:=E p hb eU
    have e0:C p (9*r) ((b:ℚ)*s^3):=by
     convert eZ using 1;ring
    exact Z p (by nlinarith[aI]) e0
   have f:=H p eW eY
   convert f using 1
   ring
 ·linarith
lemma c8 (a b t1 s1 t2 s2:ℚ)
  (h1:s1=t1^3+a*t1*s1^2+b*s1^3)
  (h2:s2=t2^3+a*t2*s2^2+b*s2^3):
  (s1-s2)*(1-a*t2*(s1+s2)-
    b*(s1^2+s1*s2+s2^2))=
   (t1-t2)*(t1^2+t1*t2+t2^2+a*s1^2):=by
 linear_combination h1-h2
lemma d7 (p:ℕ)[Fact p.Prime]
  (a b t1 s1 t2 s2:ℚ)
  (M:s1=t1^3+a*t1*s1^2+b*s1^3)
  (O:s2=t2^3+a*t2*s2^2+b*s2^3)
  (ha:C p 0 a) (hb:C p 0 b)
  {r1 r2:ℤ} (ah:1≤r1) (ao:1≤r2)
  (w:padicValRat p t1=r1) (K:padicValRat p s1=3*r1)
  (l:padicValRat p t2=r2) (L:padicValRat p s2=3*r2)
  (bC:t1=t2):s1=s2:=by
 have ba:=c8 a b t1 s1 t2 s2 M O
 have av:(s1-s2)*(1-a*t2*(s1+s2)-
   b*(s1^2+s1*s2+s2^2))=0:=by
  rw[ba,bC]
  ring
 have b7:C p 1 s1:=
  c p K (by nlinarith)
 have b8:C p 1 s2:=
  c p L (by nlinarith)
 have b9:C p 1 t2:=
  c p l (by linarith)
 have ca:C p 1 (s1+s2):=
  H p b7 b8
 have hA:C p 1 (a*t2*(s1+s2)):=by
  have h1:=E p ha b9
  have h2:=E p h1 ca
  exact Z p (m:=1) (n:=2) (by norm_num) h2
 have cb:C p 2 (s1^2):=by
  apply aW
  rw[zp,K];omega
 have cc:C p 2 (s2^2):=by
  apply aW
  rw[zp,L];omega
 have cd:C p 2 (s1*s2):=by
  have ce:s1≠0:=by intro h0;rw[h0,z0] at K;linarith
  have cf:s2≠0:=by intro h0;rw[h0,z0] at L;linarith
  apply aW
  rw[zm ce cf,K,L];omega
 have e1:C p 1 (b*(s1^2+s1*s2+s2^2)):=by
  have f:=H p
   (H p
    (Z p (m:=1) (n:=2) (by norm_num) cb)
    (Z p (m:=1) (n:=2) (by norm_num) cd))
   (Z p (m:=1) (n:=2) (by norm_num) cc)
  exact E p hb f
 have hX:C p 1
   (a*t2*(s1+s2)+b*(s1^2+s1*s2+s2^2)):=
  H p hA e1
 have bD:=c7 p (by norm_num) hX
 have cg:1-a*t2*(s1+s2)-
   b*(s1^2+s1*s2+s2^2)≠0:=by
  simpa[sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using bD.1
 exact sub_eq_zero.mp ((mul_eq_zero.mp av).resolve_right cg)
lemma bO (p:ℕ)[Fact p.Prime]
  (a b t1 s1 t2 s2:ℚ)
  (ha:C p 0 a) (hb:C p 0 b)
  (M:s1=t1^3+a*t1*s1^2+b*s1^3)
  (O:s2=t2^3+a*t2*s2^2+b*s2^3)
  {r1 r2:ℤ} (ah:1≤r1) (ao:1≤r2) (ab:r1≤r2)
  (w:padicValRat p t1=r1) (K:padicValRat p s1=3*r1)
  (l:padicValRat p t2=r2) (L:padicValRat p s2=3*r2):
  C p
   (padicValRat p (t1-t2)+2*r1) (s1-s2):=by
 have ba:=c8 a b t1 s1 t2 s2 M O
 have b7:C p 1 s1:=
  c p K (by nlinarith)
 have b8:C p 1 s2:=
  c p L (by nlinarith)
 have b9:C p 1 t2:=
  c p l (by linarith)
 have ca:=H p b7 b8
 have hA:=E p ha (E p b9 ca)
 have cb:C p 2 (s1^2):=by
  apply aW
  rw[zp,K];omega
 have cc:C p 2 (s2^2):=by
  apply aW
  rw[zp,L];omega
 have cd:C p 2 (s1*s2):=by
  have ce:s1≠0:=by intro h0;rw[h0,z0] at K;linarith
  have cf:s2≠0:=by intro h0;rw[h0,z0] at L;linarith
  apply aW
  rw[zm ce cf,K,L];omega
 have hS:=H p (H p cb cd) cc
 have ch:=E p hb hS
 have hX:=H p hA ch
 have e2:C p 1
   (a*t2*(s1+s2)+b*(s1^2+s1*s2+s2^2)):=by
  have h:=Z p (m:=1) (n:=2) (by norm_num) hX
  convert h using 2
  ring
 have bD:=c7 p (by norm_num) e2
 have cg:1-a*t2*(s1+s2)-
   b*(s1^2+s1*s2+s2^2)≠0:=by
  simpa[sub_eq_add_neg,add_assoc,add_comm,add_left_comm] using bD.1
 let k:=padicValRat p (t1-t2)
 let R:=t1^2+t1*t2+t2^2+a*s1^2
 have hR:C p (2*r1) R:=by
  have e3:C p (2*r1) (t1^2):=by
   have h:=i p w 2
   simpa using h
  have e4:C p (2*r1) (t2^2):=by
   have h:=i p l 2
   have h':C p (2*r2) (t2^2):=by
    simpa using h
   exact Z p (m:=2*r1) (n:=2*r2)
    (by nlinarith) h'
  have e5:C p (2*r1) (t1*t2):=by
   have h:=E p
    (c p w (le_refl _))
    (c p l (le_refl _))
   exact Z p (m:=2*r1) (n:=r1+r2)
    (by linarith) h
  have e6:C p (2*r1) (a*s1^2):=by
   have e7:C p (6*r1) (s1^2):=by
    have h:=i p K 2
    have h':=h
    push_cast at h'
    have ad:(2:ℤ)*(3*r1)=6*r1:=by ring
    rwa[ad] at h'
   have h:=E p ha e7
   have h':C p (6*r1) (a*s1^2):=by
    simpa using h
   exact Z p (m:=2*r1) (n:=6*r1)
    (by nlinarith) h'
  have f:=H p (H p e3 e5) e4
  exact H p f e6
 have av:C p (k+2*r1) ((t1-t2)*R):=by
  by_cases aB:t1=t2
  ·left
   rw[aB]
   simp
  ·have aD:padicValRat p (t1-t2)=k:=rfl
   have h1:C p k (t1-t2):=
    c p aD (le_refl _)
   exact E p h1 hR
 have ad:(1-a*t2*(s1+s2)-
   b*(s1^2+s1*s2+s2^2))*(s1-s2)=(t1-t2)*R:=by
  dsimp[R]
  rw[←ba]
  ring
 by_cases aL:s1-s2=0
 ·exact Or.inl aL
 ·have dx:C p (k+2*r1)
    ((1-a*t2*(s1+s2)-
     b*(s1^2+s1*s2+s2^2))*(s1-s2)):=by
   rw[ad];exact av
  have e8:padicValRat p (1-a*t2*(s1+s2)-
    b*(s1^2+s1*s2+s2^2))=0:=by
   have e9:=bD.2
   have fa:1-a*t2*(s1+s2)-
     b*(s1^2+s1*s2+s2^2)=
     1-(a*t2*(s1+s2)+b*(s1^2+s1*s2+s2^2)):=by ring
   rw[fa];exact e9
  have fb:(1-a*t2*(s1+s2)-
    b*(s1^2+s1*s2+s2^2))*(s1-s2)=
    (s1-s2)*(1-a*t2*(s1+s2)-
    b*(s1^2+s1*s2+s2^2)):=by ring
  rw[fb] at dx
  exact d6 p cg e8 dx
lemma c9 (p:ℕ)[Fact p.Prime]
  (a b t1 s1 t2 s2:ℚ)
  (ha:C p 0 a) (hb:C p 0 b)
  (M:s1=t1^3+a*t1*s1^2+b*s1^3)
  (O:s2=t2^3+a*t2*s2^2+b*s2^3)
  {r1 r2:ℤ} (ah:1≤r1) (ao:1≤r2) (ab:r1≤r2)
  (w:padicValRat p t1=r1) (K:padicValRat p s1=3*r1)
  (l:padicValRat p t2=r2) (L:padicValRat p s2=3*r2):
  C p
   (padicValRat p (t1-t2)+2*r1+r2) (s1*t2-s2*t1):=by
 let k:=padicValRat p (t1-t2)
 have hl:=bO p a b t1 s1 t2 s2 ha hb M O ah ao ab
  w K l L
 have ap:C p r2 t2:=
  c p l (le_refl _)
 have I:C p (3*r2) s2:=
  c p L (le_refl _)
 have fc:C p (k+2*r1+r2) ((s1-s2)*t2):=by
  have h:=E p hl ap
  simpa[k] using h
 have fd:C p k (t1-t2):=by
  by_cases aB:t1=t2
  ·left;exact sub_eq_zero.mpr aB
  ·exact c p (rfl:padicValRat p (t1-t2)=k)
    (le_refl _)
 have fe:C p (3*r2+k) (s2*(t1-t2)):=by
  have h:=E p I fd
  exact h
 have ff:C p (k+2*r1+r2) (s2*(t1-t2)):=
  Z p (m:=k+2*r1+r2) (n:=3*r2+k)
   (by linarith) fe
 have aX:=c4 p fc ff
 have ad:(s1-s2)*t2-s2*(t1-t2)=s1*t2-s2*t1:=by ring
 rwa[ad] at aX
lemma da (p:ℕ)[Fact p.Prime]
  (a b t1 s1 t2 s2:ℚ)
  (ha:C p 0 a) (hb:C p 0 b)
  (M:s1=t1^3+a*t1*s1^2+b*s1^3)
  (O:s2=t2^3+a*t2*s2^2+b*s2^3)
  {r1 r2:ℤ} (ah:1≤r1) (ao:1≤r2) (ab:r1≤r2)
  (w:padicValRat p t1=r1) (K:padicValRat p s1=3*r1)
  (l:padicValRat p t2=r2) (L:padicValRat p s2=3*r2)
  (hB:s1*t2-s2*t1≠0):
  ac a b t1 s1 t2 s2≠0∧
   padicValRat p (ac a b t1 s1 t2 s2)=
    3*padicValRat p (t1-t2):=by
 let k:=padicValRat p (t1-t2)
 have bC:t1≠t2:=by
  intro ht
  have hs:=d7 p a b t1 s1 t2 s2 M O ha hb
   ah ao w K l L ht
  apply hB
  rw[ht,hs]
  ring
 have fg:r1≤k:=by
  have bb:C p r1 t1:=
   c p w (le_refl _)
  have ap:C p r1 t2:=
   Z p (m:=r1) (n:=r2) ab
    (c p l (le_refl _))
  have aX:=c4 p bb ap
  rcases aX with hz | F
  ·exact absurd hz (sub_ne_zero.mpr bC)
  ·exact F
 have hl:=bO p a b t1 s1 t2 s2 ha hb M O ah ao ab
  w K l L
 have aD:C p k (t1-t2):=
  c p (rfl:padicValRat p (t1-t2)=k) (le_refl _)
 have hA:C p (3*k+4*r1)
   (a*(t1-t2)*(s1-s2)^2):=by
  have fh:C p 0 a:=ha
  have ht:=aD
  have ci:=E p hl hl
  have h1:=E p fh ht
  have h2:=E p h1 ci
  have hq:a*(t1-t2)*((s1-s2)*(s1-s2))=
    a*(t1-t2)*(s1-s2)^2:=by ring
  have he:(0+k)+(k+2*r1+(k+2*r1))=3*k+4*r1:=by ring
  rwa[hq,he] at h2
 have ch:C p (3*k+6*r1)
   (b*(s1-s2)^3):=by
  have ci:=E p hl hl
  have fi:=E p ci hl
  have h:=E p hb fi
  have hq:b*((s1-s2)*(s1-s2)*(s1-s2))=
    b*(s1-s2)^3:=by ring
  have he:0+((k+2*r1)+(k+2*r1)+(k+2*r1))=
    3*k+6*r1:=by ring
  rwa[hq,he] at h
 have fj:C p (3*k+4*r1)
   (b*(s1-s2)^3):=
  Z p (m:=3*k+4*r1) (n:=3*k+6*r1)
   (by linarith) ch
 have cj:C p (3*k+4*r1)
   (a*(t1-t2)*(s1-s2)^2+b*(s1-s2)^3):=
  H p hA fj
 have bc:(t1-t2)^3≠0:=pow_ne_zero 3 (sub_ne_zero.mpr bC)
 have bd:padicValRat p ((t1-t2)^3)=3*k:=by
  rw[zp]
  dsimp[k]
 have aC:padicValRat p (ac a b t1 s1 t2 s2)=3*k:=by
  have ad:ac a b t1 s1 t2 s2=
    (t1-t2)^3+(a*(t1-t2)*(s1-s2)^2+b*(s1-s2)^3):=by
   unfold ac;ring
  rw[ad]
  have a9:padicValRat p ((t1-t2)^3)<3*k+4*r1:=by
   rw[bd];linarith[ah]
  rw[c6 p bc a9 cj,bd]
 have am:ac a b t1 s1 t2 s2≠0:=by
  intro h0
  rw[h0,z0] at aC
  nlinarith[ah,fg]
 exact ⟨am,aC⟩
lemma d8 (p:ℕ)[Fact p.Prime]
  (a b t1 s1 t2 s2:ℚ)
  (ha:C p 0 a) (hb:C p 0 b)
  (M:s1=t1^3+a*t1*s1^2+b*s1^3)
  (O:s2=t2^3+a*t2*s2^2+b*s2^3)
  {r1 r2:ℤ} (ah:1≤r1) (ao:1≤r2) (ab:r1≤r2)
  (w:padicValRat p t1=r1) (K:padicValRat p s1=3*r1)
  (l:padicValRat p t2=r2) (L:padicValRat p s2=3*r2):
  C p
   (padicValRat p (t1-t2)+2*r1+r2+
    padicValRat p (t1-t2)+2*r1+padicValRat p (t1-t2))
   (aw a b t1 s1 t2 s2):=by
 let k:=padicValRat p (t1-t2)
 have hl:=bO p a b t1 s1 t2 s2 ha hb M O ah ao ab
  w K l L
 have hB:=c9 p a b t1 s1 t2 s2 ha hb M O ah ao ab
  w K l L
 have aD:C p k (t1-t2):=by
  by_cases aB:t1=t2
  ·left;exact sub_eq_zero.mpr aB
  ·exact c p (rfl:padicValRat p (t1-t2)=k)
    (le_refl _)
 have aY:C p 0 (2*a):=by
  have h:=c5 p 2 ha
  simpa using h
 have fk:C p 0 (3*b):=by
  have h:=c5 p 3 hb
  simpa using h
 have fl:C p k (2*a*(t1-t2)):=by
  have h:=E p aY aD
  simpa using h
 have fm:C p (k+2*r1) (3*b*(s1-s2)):=by
  have h:=E p fk hl
  simpa using h
 have fn:C p k (3*b*(s1-s2)):=
  Z p (m:=k) (n:=k+2*r1) (by linarith) fm
 have fo:=H p fl fn
 have hCeq:2*a*(t1-t2)+3*b*(s1-s2)=
   2*a*(t1-t2)+3*b*(s1-s2):=rfl
 have fp:=E p hl hB
 have ck:=E p fp fo
 unfold aw
 have ay:=c3 p ck
 convert ay using 2
 ring
lemma d9 (p:ℕ)[Fact p.Prime]
  (a b t1 s1 t2 s2:ℚ)
  (ha:C p 0 a) (hb:C p 0 b)
  (af:s1≠0) (I:s2≠0)
  (M:s1=t1^3+a*t1*s1^2+b*s1^3)
  (O:s2=t2^3+a*t2*s2^2+b*s2^3)
  {r1 r2:ℤ} (ah:1≤r1) (ao:1≤r2) (ab:r1≤r2)
  (w:padicValRat p t1=r1) (K:padicValRat p s1=3*r1)
  (l:padicValRat p t2=r2) (L:padicValRat p s2=3*r2)
  (hB:s1*t2-s2*t1≠0):
  g t1 s1 t2 s2≠0∧
   C p (3*r1) (1/g t1 s1 t2 s2):=by
 let B:=s1*t2-s2*t1
 let D:=ac a b t1 s1 t2 s2
 let k:=padicValRat p (t1-t2)
 have be:=da p a b t1 s1 t2 s2 ha hb M O
  ah ao ab w K l L hB
 obtain ⟨am,aC⟩:=be
 have fq:padicValRat p D=3*k:=by
  simpa[D,k] using aC
 have aZ:=c1 a b t1 s1 t2 s2 af I M O hB
 have ar:g t1 s1 t2 s2≠0:=by
  intro o
  rw[o,mul_zero] at aZ
  exact mul_ne_zero (mul_ne_zero af I) am aZ
 have fr:s1*s2*D≠0:=
  mul_ne_zero (mul_ne_zero af I) am
 have cl:1/g t1 s1 t2 s2=B^3/(s1*s2*D):=by
  have fs:s1*s2*D=B^3*g t1 s1 t2 s2:=by
   simpa[B,D] using aZ
  have ft:B^3≠0:=pow_ne_zero 3 hB
  calc
   1/g t1 s1 t2 s2=B^3/(B^3*g t1 s1 t2 s2):=by
    field_simp[ar,ft]
    exact(div_self (show B≠0 from hB)).symm
   _=B^3/(s1*s2*D):=by rw[←fs]
 have fu:=c9 p a b t1 s1 t2 s2 ha hb M O
  ah ao ab w K l L
 have fv:C p (k+2*r1+r2) B:=by
  dsimp[B,k]
  simpa[add_assoc] using fu
 have fw:C p (3*(k+2*r1+r2)) (B^3):=by
  have h:=bN p fv 3
  simpa using h
 have bf:s1≠0:=af
 have bg:s2≠0:=I
 have fx:s1*s2≠0:= mul_ne_zero bf bg
 have fy:padicValRat p (s1*s2)=3*r1+3*r2:=by
  rw[zm bf bg,K,L]
 have bE:padicValRat p ((s1*s2)*D)=(3*r1+3*r2)+3*k:=by
  rw[zm fx am,fy,fq]
 have aM:=bt p fr bE fw
 have fz:3*(k+2*r1+r2)-((3*r1+3*r2)+3*k)=3*r1:=by ring
 have cm:C p (3*r1) (B^3/((s1*s2)*D)):=by
  have h:=aM
  rwa[fz] at h
 refine ⟨ar,?_⟩
 rw[cl]
 exact cm
lemma ea (a b t1 s1 t2 s2:ℚ)
  (af:s1≠0) (I:s2≠0)
  (M:s1=t1^3+a*t1*s1^2+b*s1^3)
  (O:s2=t2^3+a*t2*s2^2+b*s2^3)
  (hB:s1*t2-s2*t1≠0)
  (hD:ac a b t1 s1 t2 s2≠0):
  cX t1 s1 t2 s2/g t1 s1 t2 s2-(t1+t2)=
   aw a b t1 s1 t2 s2/ac a b t1 s1 t2 s2:=by
 let B:=s1*t2-s2*t1
 let D:=ac a b t1 s1 t2 s2
 let N:=aw a b t1 s1 t2 s2
 have cn:=c1 a b t1 s1 t2 s2 af I M O hB
 have fA:=d1 a b t1 s1 t2 s2 af I M O hB
 have ar:g t1 s1 t2 s2≠0:=by
  intro o
  rw[o,mul_zero] at cn
  exact mul_ne_zero (mul_ne_zero af I) hD cn
 have co:B^3*
   (cX t1 s1 t2 s2*D-(t1+t2)*g t1 s1 t2 s2*D-
    N*g t1 s1 t2 s2)=0:=by
  have hs:=cn
  have ht:=fA
  dsimp[B] at hs ht ⊢
  linear_combination D*ht+((t1+t2)*D+N)*hs
 have fB:B^3≠0:=pow_ne_zero 3 hB
 have dy:cX t1 s1 t2 s2*D-(t1+t2)*g t1 s1 t2 s2*D-
   N*g t1 s1 t2 s2=0:=
  (mul_eq_zero.mp co).resolve_left fB
 have b1:cX t1 s1 t2 s2/g t1 s1 t2 s2-(t1+t2)=
   N/D:=by
  dsimp[N,D] at dy ⊢
  field_simp[ar,hD]
  linarith[dy]
 exact b1
lemma db (p:ℕ)[Fact p.Prime]
  (a b t s:ℚ) (ha:C p 0 a) (hb:C p 0 b)
  {r:ℤ} (hr:1≤r) (ht:padicValRat p t=r)
  (hs:padicValRat p s=3*r)
  (v:s=t^3+a*t*s^2+b*s^3):
  C p (7*r) (s-t^3):=by
 have b5:s-t^3=a*t*s^2+b*s^3:=by
  linear_combination v
 rw[b5]
 have bh:C p r t:=
  c p ht (le_refl _)
 have I:C p (6*r) (s^2):=by
  have h:=i p hs 2
  have he:(2:ℤ)*(3*r)=6*r:=by ring
  have h':=h
  push_cast at h'
  rwa[he] at h'
 have aN:C p (9*r) (s^3):=by
  have h:=i p hs 3
  have he:(3:ℤ)*(3*r)=9*r:=by ring
  have h':=h
  push_cast at h'
  rwa[he] at h'
 have cp:C p (7*r) (a*(t*s^2)):=by
  have b6:C p (7*r) (t*s^2):=by
   have h:=E p bh I
   have he:r+6*r=7*r:=by ring
   have h':=h
   rwa[he] at h'
  have h:=E p ha b6
  have he:0+7*r=7*r:=by ring
  have h':=h
  rwa[he] at h'
 have fC:C p (7*r) (a*t*s^2):=
  aG p cp (by ring)
 have cq:C p (9*r) (b*s^3):=by
  have h:=E p hb aN
  have he:0+9*r=9*r:=by ring
  have h':=h
  rwa[he] at h'
 have h2:C p (7*r) (b*s^3):=
  Z p (m:=7*r) (n:=9*r) (by nlinarith) cq
 exact H p fC h2
lemma eb (p:ℕ)[Fact p.Prime]
  (a b t s:ℚ) (ha:C p 0 a) (hb:C p 0 b)
  {r:ℤ} (hr:1≤r) (ht:padicValRat p t=r)
  (hs:padicValRat p s=3*r)
  (v:s=t^3+a*t*s^2+b*s^3):
  ai a b t s≠0∧padicValRat p (ai a b t s)=6*r:=by
 have aB:t≠0:=by
  intro h0;rw[h0,z0] at ht;linarith
 have aL:s≠0:=by
  intro h0;rw[h0,z0] at hs;linarith
 let ε:=s-t^3
 have hε:C p (7*r) ε:=by
  dsimp[ε]
  exact db p a b t s ha hb hr ht hs v
 have ap:C p (2*r) (t^2):=by
  have h:=i p ht 2
  simpa using h
 have cr:C p (3*r) (t^3):=by
  have h:=i p ht 3
  simpa using h
 have ht6:C p (6*r) (t^6):=by
  have h:=i p ht 6
  have he:(6:ℤ)*r=6*r:=rfl
  simpa using h
 have I:C p (6*r) (s^2):=by
  have h:=i p hs 2
  have he:(2:ℤ)*(3*r)=6*r:=by ring
  have h':=h
  push_cast at h'
  rwa[he] at h'
 have aN:C p (9*r) (s^3):=by
  have h:=i p hs 3
  have he:(3:ℤ)*(3*r)=9*r:=by ring
  have h':=h
  push_cast at h'
  rwa[he] at h'
 have cs:C p (12*r) (s^4):=by
  have h:=i p hs 4
  have he:(4:ℤ)*(3*r)=12*r:=by ring
  have h':=h
  push_cast at h'
  rwa[he] at h'
 have fD:C p (18*r) (s^6):=by
  have h:=i p hs 6
  have he:(6:ℤ)*(3*r)=18*r:=by ring
  have h':=h
  push_cast at h'
  rwa[he] at h'
 have ad:ai a b t s=-t^6+
   (-20*t^3*ε+8*ε^2+a^3*s^6+9*a^2*s^4*t^2-
    12*a*s^3*t+27*a*s^2*t^4):=by
  unfold ai
  dsimp[ε]
  ring
 have cj:C p (10*r)
   (-20*t^3*ε+8*ε^2+a^3*s^6+9*a^2*s^4*t^2-
    12*a*s^3*t+27*a*s^2*t^4):=by
  have fE:C p 0 (-20:ℚ):=by
   have h:=ag p (-20)
   simpa using h
  have h8:C p 0 (8:ℚ):=by
   have h:=ag p 8
   simpa using h
  have h9:C p 0 (9:ℚ):=by
   have h:=ag p 9
   simpa using h
  have fF:C p 0 (-12:ℚ):=by
   have h:=ag p (-12)
   simpa using h
  have fG:C p 0 (27:ℚ):=by
   have h:=ag p 27
   simpa using h
  have fH:C p (3*r+7*r) (t^3*ε):=
   E p cr hε
  have cp:=E p fE fH
  have fI:0+(3*r+7*r)=10*r:=by ring
  have fJ:(-20:ℚ)*(t^3*ε)=-20*t^3*ε:=by ring
  have h1:C p (10*r) (-20*t^3*ε):=by
   have h':=cp
   rwa[fI,fJ] at h'
  have hε2:C p (14*r) (ε^2):=by
   have h:=E p hε hε
   have he:7*r+7*r=14*r:=by ring
   have hq:ε*ε=ε^2:=by ring
   have h':=h
   rwa[he,hq] at h'
  have cq:=E p h8 hε2
  have fK:0+14*r=14*r:=by ring
  have fL:(8:ℚ)*ε^2=8*ε^2:=by ring
  have fM:C p (14*r) (8*ε^2):=by
   have h':=cq
   rwa[fK,fL] at h'
  have h2:C p (10*r) (8*ε^2):=
   Z p (m:=10*r) (n:=14*r) (by nlinarith) fM
  have aY:C p 0 (a^2):=by
   have h:=E p ha ha
   have hq:a*a=a^2:=by ring
   rwa[show(0:ℤ)+0=0 by ring,hq] at h
  have fN:C p 0 (a^3):=by
   have h:=E p aY ha
   have hq:a^2*a=a^3:=by ring
   rwa[show(0:ℤ)+0=0 by ring,hq] at h
  have fO:=E p fN fD
  have fP:0+18*r=18*r:=by ring
  have hq3:a^3*s^6=a^3*s^6:=rfl
  have fQ:C p (18*r) (a^3*s^6):=by
   have h':=fO
   rwa[fP] at h'
  have h3:C p (10*r) (a^3*s^6):=
   Z p (m:=10*r) (n:=18*r) (by nlinarith) fQ
  have ct:=E p aY cs
  have fR:=E p ct ap
  have fS:=E p h9 fR
  have fT:(9:ℚ)*(a^2*s^4*t^2)=
    9*a^2*s^4*t^2:=by ring
  have fU:(0:ℤ)+(0+12*r+2*r)=14*r:=by ring
  have fV:C p (14*r) (9*a^2*s^4*t^2):=by
   have h':=fS
   rwa[fU,fT] at h'
  have h4:C p (10*r) (9*a^2*s^4*t^2):=
   Z p (m:=10*r) (n:=14*r) (by nlinarith) fV
  have bh:C p r t:=
   c p ht (le_refl _)
  have fW:=E p ha aN
  have fX:=E p fW bh
  have fY:=E p fF fX
  have fZ:(-12:ℚ)*(a*s^3*t)=-12*a*s^3*t:=by ring
  have f0:(0:ℤ)+(0+9*r+r)=10*r:=by ring
  have h5:C p (10*r) (-12*a*s^3*t):=by
   have h':=fY
   rwa[f0,fZ] at h'
  have dz:C p (4*r) (t^4):=by
   have h:=i p ht 4
   simpa using h
  have f1:=E p ha I
  have f2:=E p f1 dz
  have cu:=E p fG f2
  have f3:(27:ℚ)*(a*s^2*t^4)=27*a*s^2*t^4:=by ring
  have f4:(0:ℤ)+(0+6*r+4*r)=10*r:=by ring
  have h6:C p (10*r) (27*a*s^2*t^4):=by
   have h':=cu
   rwa[f4,f3] at h'
  have f:=H p
   (H p
    (H p
     (H p
      (H p h1 h2) h3) h4) h5) h6
  exact aG p f (by ring)
 have bc:(-t^6)≠0:=neg_ne_zero.mpr (pow_ne_zero 6 aB)
 have bd:padicValRat p (-t^6)=6*r:=by
  rw[padicValRat.neg,zp,ht]
  ring
 have a9:padicValRat p (-t^6)<10*r:=by
  rw[bd];nlinarith[hr]
 have bE:padicValRat p (ai a b t s)=6*r:=by
  rw[ad]
  rw[c6 p bc a9 cj,bd]
 have f5:ai a b t s≠0:=by
  intro h0
  rw[h0,z0] at bE
  nlinarith[hr]
 exact ⟨f5,bE⟩
lemma ec (p:ℕ)[Fact p.Prime]
  (a b t s:ℚ) (ha:C p 0 a) (hb:C p 0 b)
  {r:ℤ} (hr:1≤r) (ht:padicValRat p t=r)
  (hs:padicValRat p s=3*r)
  (v:s=t^3+a*t*s^2+b*s^3):
  C p (11*r) (ax a b t s):=by
 have aB:t≠0:=by
  intro h0;rw[h0,z0] at ht;linarith
 have aL:s≠0:=by
  intro h0;rw[h0,z0] at hs;linarith
 let ε:=s-t^3
 have hε:C p (7*r) ε:=by
  dsimp[ε]
  exact db p a b t s ha hb hr ht hs v
 have ap:C p (2*r) (t^2):=by
  simpa using i p ht 2
 have cr:C p (3*r) (t^3):=by
  simpa using i p ht 3
 have dz:C p (4*r) (t^4):=by
  simpa using i p ht 4
 have ht10:C p (10*r) (t^10):=by
  have h:=i p ht 10
  simpa using h
 have I:C p (6*r) (s^2):=by
  have h:=i p hs 2
  have he:(2:ℤ)*(3*r)=6*r:=by ring
  have h':=h;push_cast at h';rwa[he] at h'
 have aN:C p (9*r) (s^3):=by
  have h:=i p hs 3
  have he:(3:ℤ)*(3*r)=9*r:=by ring
  have h':=h;push_cast at h';rwa[he] at h'
 have cs:C p (12*r) (s^4):=by
  have h:=i p hs 4
  have he:(4:ℤ)*(3*r)=12*r:=by ring
  have h':=h;push_cast at h';rwa[he] at h'
 have bh:C p r t:=
  c p ht (le_refl _)
 have h3:C p 0 (3:ℚ):=by
  have h:=ag p 3;simpa using h
 have f6:C p 0 (6:ℚ):=by
  have h:=ag p 6;simpa using h
 have f7:C p 0 (-9:ℚ):=by
  have h:=ag p (-9);simpa using h
 have f8:C p 0 (-2:ℚ):=by
  have h:=ag p (-2);simpa using h
 have f9:C p (6*r) (a*s^2):=by
  have h:=E p ha I
  have he:0+6*r=6*r:=by ring
  have hq:a*s^2=a*s^2:=rfl
  have h':=h;rwa[he] at h'
 have ga:C p (2*r) (a*s^2):=
  Z p (m:=2*r) (n:=6*r) (by nlinarith) f9
 have gb:=E p h3 ap
 have gc:C p (2*r) (3*t^2):=by
  have he:0+2*r=2*r:=by ring
  have h':=gb;rwa[he] at h'
 have gd:C p (2*r) (a*s^2+3*t^2):=
  H p ga gc
 have aY:C p 0 (a^2):=by
  have h:=E p ha ha
  have hq:a*a=a^2:=by ring
  rwa[show(0:ℤ)+0=0 by ring,hq] at h
 have ct:=E p aY cs
 have ge:=E p ct bh
 have gf:C p (13*r) (a^2*s^4*t):=by
  have he:(0:ℤ)+12*r+r=13*r:=by ring
  have h':=ge;rwa[he] at h'
 have gg:C p (9*r) (a^2*s^4*t):=
  Z p (m:=9*r) (n:=13*r) (by nlinarith) gf
 have gh:=E p ha aN
 have gi:C p (9*r) (a*s^3):=by
  have he:(0:ℤ)+9*r=9*r:=by ring
  have h':=gh;rwa[he] at h'
 have cu:=E p f6 ha
 have gj:=E p cu I
 have gk:=E p gj cr
 have gl:C p (9*r) (6*a*s^2*t^3):=by
  have he:(0:ℤ)+0+6*r+3*r=9*r:=by ring
  have h':=gk;rwa[he] at h'
 have gm:=E p f7 ap
 have gn:=E p gm hε
 have go:C p (9*r) (-9*t^2*ε):=by
  have he:(0:ℤ)+2*r+7*r=9*r:=by ring
  have h':=gn;rwa[he] at h'
 have gp:=H p
  (H p (H p gg gi) gl) go
 have gq:C p (9*r)
   (a^2*s^4*t+a*s^3+6*a*s^2*t^3-
    9*s*t^2+9*t^5):=by
  have hq:a^2*s^4*t+a*s^3+6*a*s^2*t^3-
    9*s*t^2+9*t^5=
    a^2*s^4*t+a*s^3+6*a*s^2*t^3+
     (-9*t^2*ε):=by
   dsimp[ε];ring
  exact aG p gp hq.symm
 have av:=E p gd gq
 have ck:=E p f8 av
 have he:(0:ℤ)+(2*r+9*r)=11*r:=by ring
 have hq:(-2:ℚ)*((a*s^2+3*t^2)*
   (a^2*s^4*t+a*s^3+6*a*s^2*t^3-
    9*s*t^2+9*t^5))=
   ax a b t s:=by
  unfold ax;ring
 have h':=ck
 rw[he,hq] at h'
 exact h'
lemma bu (p:ℕ)[Fact p.Prime]
  (a b t s:ℚ) (ha:C p 0 a) (hb:C p 0 b)
  {r:ℤ} (hr:1≤r) (ht:padicValRat p t=r)
  (hs:padicValRat p s=3*r)
  (v:s=t^3+a*t*s^2+b*s^3):
  G t s a≠0∧
   C p (3*r) (1/G t s a)∧
   C p (3*r) (dX t s a/G t s a-2*t):=by
 have aB:t≠0:=by
  intro h0;rw[h0,z0] at ht;linarith
 have aL:s≠0:=by
  intro h0;rw[h0,z0] at hs;linarith
 have be:=eb p a b t s ha hb hr ht hs v
 obtain ⟨am,aC⟩:=be
 have aZ:=d2 a b t s aL
 have ar:G t s a≠0:=by
  intro o
  apply am
  rw[aZ,o,mul_zero]
 have gr:C p 0 (-8:ℚ):=by
  have h:=ag p (-8);simpa using h
 have aN:C p (9*r) (s^3):=by
  have h:=i p hs 3
  have he:(3:ℤ)*(3*r)=9*r:=by ring
  have h':=h;push_cast at h';rwa[he] at h'
 have gs:C p (9*r) (-8*s^3):=by
  have h:=E p gr aN
  have he:(0:ℤ)+9*r=9*r:=by ring
  have hq:(-8:ℚ)*s^3=-8*s^3:=by ring
  have h':=h;rwa[he,hq] at h'
 have dA:ai a b t s=-8*s^3*G t s a:=aZ
 have bc:(-8*s^3:ℚ)≠0:=by
  have h8:(-8:ℚ)≠0:=by norm_num
  exact mul_ne_zero h8 (pow_ne_zero 3 aL)
 have cl:1/G t s a=-8*s^3/ai a b t s:=by
  calc
   1/G t s a=(-8*s^3)/(-8*s^3*G t s a):=by
    field_simp[ar,bc]
   _=(-8*s^3)/ai a b t s:=by rw[←dA]
 have gt:C p (3*r) (1/G t s a):=by
  rw[cl]
  have aM:=bt p am aC gs
  have he:9*r-6*r=3*r:=by ring
  have h':=aM
  rwa[he] at h'
 have gu:=d3 a b t s aL
 have co:(dX t s a-2*t*G t s a)*ai a b t s=
   ax a b t s*G t s a:=by
  calc
   (dX t s a-2*t*G t s a)*ai a b t s=
     (dX t s a-2*t*G t s a)*
      (-8*s^3*G t s a):=by rw[dA]
   _=(-8*s^3*dX t s a+
      16*s^3*t*G t s a)*G t s a:=by ring
   _=ax a b t s*G t s a:=by rw[gu]
 have gv:dX t s a/G t s a-2*t=
   ax a b t s/ai a b t s:=by
  field_simp[ar,am]
  linarith[co]
 have gw:C p (3*r)
   (dX t s a/G t s a-2*t):=by
  rw[gv]
  have hN:=ec p a b t s ha hb hr ht hs v
  have aM:=bt p am aC hN
  have he:11*r-6*r=5*r:=by ring
  have h5:C p (5*r) (ax a b t s/ai a b t s):=by
   have h':=aM;rwa[he] at h'
  exact Z p (m:=3*r) (n:=5*r) (by nlinarith[hr]) h5
 exact ⟨ar,gt,gw⟩
noncomputable def pX {a b:ℤ}:(S a b).Point→ℚ
 | .zero=>0
 | .some x _ _=>x
noncomputable def pY {a b:ℤ}:(S a b).Point→ℚ
 | .zero=>0
 | .some _ y _=>y
noncomputable def T (a b:ℤ):(S a b).Point→ℚ
 | .zero=>0
 | .some x y _=>x/y
noncomputable def sO (a b:ℤ):(S a b).Point→ℚ
 | .zero=>0
 | .some _ y _=>1/y
@[simp] lemma pX_zero (a b:ℤ):pX (a:=a) (b:=b) .zero=0:=rfl
@[simp] lemma pY_zero (a b:ℤ):pY (a:=a) (b:=b) .zero=0:=rfl
@[simp] lemma pX_some (a b:ℤ) {x y:ℚ} (h:(S a b).Nonsingular x y):
  pX (a:=a) (b:=b) (.some x y h)=x:=rfl
@[simp] lemma pY_some (a b:ℤ) {x y:ℚ} (h:(S a b).Nonsingular x y):
  pY (a:=a) (b:=b) (.some x y h)=y:=rfl
@[simp] lemma tzero (a b:ℤ):T a b .zero=0:=rfl
@[simp] lemma szero (a b:ℤ):sO a b .zero=0:=rfl
@[simp] lemma tsome (a b:ℤ) {x y:ℚ} (h:(S a b).Nonsingular x y):
  T a b (.some x y h)=x/y:=rfl
@[simp] lemma ssome (a b:ℤ) {x y:ℚ} (h:(S a b).Nonsingular x y):
  sO a b (.some x y h)=1/y:=rfl
def e (a b:ℤ) (p:ℕ) (r:ℕ)
  (P:(S a b).Point):Prop:=
 P=.zero∨∃ x y h,P=.some x y h∧padicValRat p x<0∧
  (r:ℤ)≤padicValRat p x-padicValRat p y
lemma ed (a b:ℤ) (p r:ℕ):
  e a b p r .zero:=Or.inl rfl
lemma bv {a b:ℤ} (p r:ℕ) {x y:ℚ}
  (h:(S a b).Nonsingular x y)
  (j:padicValRat p x<0)
  (hr:(r:ℤ)≤padicValRat p x-padicValRat p y):
  e a b p r (.some x y h):=
 Or.inr ⟨x,y,h,rfl,j,hr⟩
lemma ee (a b:ℤ) (P:(S a b).Point):
  T a b (-P)=-T a b P:=by
 cases P with
 | zero=>rfl
 | some x y h=>
  simp only[tsome]
  rw[show-(some x y h)=some x
   ((S a b).negY x y) ((nonsingular_neg ..).mpr h) by
    rw[neg_some]]
  simp[div_neg]

lemma a4 {a b:ℤ} {x1 y1:ℚ} {h1:(S a b).Nonsingular x1 y1}
  {x2 y2:ℚ} {h2:(S a b).Nonsingular x2 y2}
  (h:some x1 y1 h1=some x2 y2 h2):
  x1=x2∧y1=y2:=by
 cases h
 exact ⟨rfl,rfl⟩
lemma dc
  (a b:ℤ) (p:ℕ)[Fact p.Prime] {r:ℕ}
  {x1 y1:ℚ} (h1:(S a b).Nonsingular x1 y1)
  {x2 y2:ℚ} (h2:(S a b).Nonsingular x2 y2)
  (aE:padicValRat p x1<0) (_hvx2:padicValRat p x2<0)
  (bi:(r:ℤ)≤padicValRat p x1-padicValRat p y1)
  (_hr2lev:(r:ℤ)≤padicValRat p x2-padicValRat p y2)
  (hx:x1≠x2)
  {r1 r2:ℤ} (aO:0<r1) (bF:0<r2) (ab:r1≤r2)
  (w:padicValRat p (x1/y1)=r1)
  (K:padicValRat p (1/y1)=3*r1)
  (l:padicValRat p (x2/y2)=r2)
  (L:padicValRat p (1/y2)=3*r2):
  e a b p r
    (some x1 y1 h1+some x2 y2 h2)∧
   C p (3*(r:ℤ))
    (T a b (some x1 y1 h1+some x2 y2 h2)-
     T a b (some x1 y1 h1)-
     T a b (some x2 y2 h2)):=by
 let P:(S a b).Point:=.some x1 y1 h1
 let Q:(S a b).Point:=.some x2 y2 h2
 let t1:=x1/y1
 let s1:=1/y1
 let t2:=x2/y2
 let s2:=1/y2
 have cv:=au h1
 have cw:=au h2
 have V:y1≠0:=by
  intro h0;rw[h0,div_zero,z0] at K;linarith
 have ae:y2≠0:=by
  intro h0;rw[h0,div_zero,z0] at L;linarith
 have M:s1=t1^3+(a:ℚ)*t1*s1^2+(b:ℚ)*s1^3:=by
  dsimp[t1,s1]
  exact bs a b cv V
 have O:s2=t2^3+(a:ℚ)*t2*s2^2+(b:ℚ)*s2^3:=by
  dsimp[t2,s2]
  exact bs a b cw ae
 have ha:C p 0 (a:ℚ):=ag p a
 have hb:C p 0 (b:ℚ):=ag p b
 have cx:padicValRat p t1=r1:=w
 have cy:padicValRat p s1=3*r1:=K
 have cz:padicValRat p t2=r2:=l
 have cA:padicValRat p s2=3*r2:=L
 have hB:s1*t2-s2*t1≠0:=by
  have ad:s1*t2-s2*t1=(x2-x1)/(y1*y2):=by
   dsimp[t1,s1,t2,s2]
   field_simp[V,ae]
  rw[ad]
  exact div_ne_zero (sub_ne_zero.mpr (Ne.symm hx)) (mul_ne_zero V ae)
 have bf:s1≠0:=by dsimp[s1];exact one_div_ne_zero V
 have bg:s2≠0:=by dsimp[s2];exact one_div_ne_zero ae
 have be:=da p (a:ℚ) (b:ℚ) t1 s1 t2 s2 ha hb
  M O (by linarith) (by linarith) ab cx cy cz cA hB
 obtain ⟨am,aC⟩:=be
 have gx:=d9 p (a:ℚ) (b:ℚ) t1 s1 t2 s2 ha hb bf bg
  M O (by linarith) (by linarith) ab cx cy cz cA hB
 obtain ⟨gy,gz⟩:=gx
 have gA:=d8 p (a:ℚ) (b:ℚ) t1 s1 t2 s2 ha hb
  M O (by linarith) (by linarith) ab cx cy cz cA
 have gB:=ea (a:ℚ) (b:ℚ) t1 s1 t2 s2 bf bg
  M O hB am
 have an:=add_of_X_ne (W:=S a b) (h₁:=h1) (h₂:=h2) hx
 have bj:=dZ a b V ae hx
 have bk:=d0 a b V ae hx
 have cB:P+Q≠.zero:=by
  dsimp[P,Q]
  rw[an]
  exact some_ne_zero _
 have aP:C p (3*(r:ℤ))
   (T a b (P+Q)-T a b P-T a b Q):=by
  cases a0:P+Q with
  | zero=>exact absurd a0 cB
  | some x3 y3 h3=>
   have cC:=a4 (a0.symm.trans an)
   obtain ⟨aQ,aR⟩:=cC
   have dB:x3=cX t1 s1 t2 s2:=by
    rw[aQ];exact bj.symm
   have bG:y3=g t1 s1 t2 s2:=by
    rw[aR];exact bk.symm
   have hP:T a b P=t1:=rfl
   have hQ:T a b Q=t2:=rfl
   have gC:T a b (P+Q)-T a b P-T a b Q=
     aw (a:ℚ) (b:ℚ) t1 s1 t2 s2/
      ac (a:ℚ) (b:ℚ) t1 s1 t2 s2:=by
    rw[a0]
    simp only[tsome]
    rw[hP,hQ,dB,bG]
    linear_combination gB
   have bl:x1≠0:=by
    intro h0;rw[h0,z0] at aE;linarith
   have bH:padicValRat p x1-padicValRat p y1=r1:=by
    rw[←w,zd bl V]
   have cD:(r:ℤ)≤r1:=by linarith
   let k:=padicValRat p (t1-t2)
   have a8:C p (3*k+4*r1+r2)
     (aw (a:ℚ) (b:ℚ) t1 s1 t2 s2):=by
    have h:=gA
    have he:k+2*r1+r2+k+2*r1+k=3*k+4*r1+r2:=by
     dsimp[k];ring
    have h':=h
    rwa[he] at h'
   have gD:padicValRat p
     (ac (a:ℚ) (b:ℚ) t1 s1 t2 s2)=3*k:=by
    dsimp[k]
    simpa using aC
   have aM:=bt p am gD a8
   have gE:3*k+4*r1+r2-3*k=4*r1+r2:=by ring
   have cm:C p (4*r1+r2)
     (aw (a:ℚ) (b:ℚ) t1 s1 t2 s2/
      ac (a:ℚ) (b:ℚ) t1 s1 t2 s2):=by
    have h:=aM
    rwa[gE] at h
   rw[←a0,gC]
   exact Z p (m:=3*(r:ℤ)) (n:=4*r1+r2)
    (by linarith[cD,aO,bF]) cm
 have cE:e a b p r (P+Q):=by
  cases a0:P+Q with
  | zero=>exact Or.inl rfl
  | some x3 y3 h3=>
   have cC:=a4 (a0.symm.trans an)
   obtain ⟨aQ,aR⟩:=cC
   have dB:x3=cX t1 s1 t2 s2:=by
    rw[aQ];exact bj.symm
   have bG:y3=g t1 s1 t2 s2:=by
    rw[aR];exact bk.symm
   have aS:y3≠0:=by
    rw[bG];exact gy
   have bm:padicValRat p (1/y3)=-padicValRat p y3:=by
    rw[zd one_ne_zero aS,z1]
    ring
   have bn:C p (3*r1) (1/y3):=by
    rw[show 1/y3=1/g t1 s1 t2 s2 by rw[bG]]
    exact gz
   have cF:0<padicValRat p (1/y3):=by
    rcases bn with h0 | F
    ·exact absurd h0 (one_div_ne_zero aS)
    ·linarith[aO]
   have cG:padicValRat p y3<0:=by
    linarith[bm,cF]
   have cH:=au h3
   rcases a2 (p:=p) a b cH with
    ⟨bo,bp,rr,gF,gG,cI⟩ | ⟨bo,bp⟩
   ·have gH:padicValRat p x3-padicValRat p y3=rr:=by
     linarith
    have cJ:3*r1≤padicValRat p (1/y3):=by
     rcases bn with h0 | F
     ·exact absurd h0 (one_div_ne_zero aS)
     ·exact F
    have gI:r1≤rr:=by
     linarith[cJ,bm,cI]
    have bl:x1≠0:=by
     intro h0;rw[h0,z0] at aE;linarith
    have bH:padicValRat p x1-padicValRat p y1=r1:=by
     rw[←w,zd bl V]
    have cD:(r:ℤ)≤r1:=by linarith
    exact bv p r h3 bo (by linarith)
   ·linarith[bp,cG]
 exact ⟨cE,aP⟩
lemma ef
  (a b:ℤ) (p:ℕ)[Fact p.Prime] {r:ℕ}
  {x y:ℚ} (h:(S a b).Nonsingular x y)
  (j:padicValRat p x<0)
  (hrlev:(r:ℤ)≤padicValRat p x-padicValRat p y):
  e a b p r
    (some x y h+some x y h)∧
   C p (3*(r:ℤ))
    (T a b (some x y h+some x y h)-
     T a b (some x y h)-
     T a b (some x y h)):=by
 let P:(S a b).Point:=.some x y h
 let t:=x/y
 let s:=1/y
 have J:=au h
 obtain ⟨r1,aO,hy,hx,aA,aK,dC,dD⟩:=
  a3 a b p J j
 have v:s=t^3+(a:ℚ)*t*s^2+(b:ℚ)*s^3:=by
  dsimp[t,s]
  exact bs a b J hy
 have ha:C p 0 (a:ℚ):=ag p a
 have hb:C p 0 (b:ℚ):=ag p b
 have cK:padicValRat p t=r1:=aA
 have gJ:padicValRat p s=3*r1:=aK
 have bI:=bu p (a:ℚ) (b:ℚ) t s ha hb
  (by linarith) cK gJ v
 obtain ⟨gK,gL,gM⟩:=bI
 have cL:y≠(S a b).negY x y:=by
  rw[aF]
  intro hyneg
  apply hy
  linarith
 have an:=add_self_of_Y_ne (W:=S a b) (h₁:=h) cL
 have bj:=d4 a b (x:=x) (y:=y) hy
 have bk:=d5 a b (x:=x) (y:=y) hy
 have cB:P+P≠.zero:=by
  dsimp[P]
  rw[an]
  exact some_ne_zero _
 have aP:C p (3*(r:ℤ))
   (T a b (P+P)-T a b P-T a b P):=by
  cases bJ:P+P with
  | zero=>exact absurd bJ cB
  | some x3 y3 h3=>
   have cM:=a4 (bJ.symm.trans an)
   obtain ⟨aQ,aR⟩:=cM
   have dE:x3=dX t s (a:ℚ):=by
    rw[aQ]
    exact bj.symm
   have bK:y3=G t s (a:ℚ):=by
    rw[aR]
    exact bk.symm
   have hP:T a b P=t:=rfl
   simp only[tsome]
   rw[hP,dE,bK]
   have hle:(r:ℤ)≤r1:=by
    have aj:x≠0:=by
     intro h0;rw[h0,z0] at j;linarith
    have bH:padicValRat p x-padicValRat p y=r1:=by
     rw[←cK,zd aj hy]
    linarith
   have gN:C p (3*(r:ℤ))
     (dX t s (a:ℚ)/G t s (a:ℚ)-2*t):=
    Z p (m:=3*(r:ℤ)) (n:=3*r1)
     (by linarith) gM
   exact aG p gN (by ring)
 have cE:e a b p r (P+P):=by
  cases bJ:P+P with
  | zero=>exact Or.inl rfl
  | some x3 y3 h3=>
   have cM:=a4 (bJ.symm.trans an)
   obtain ⟨aQ,aR⟩:=cM
   have dE:x3=dX t s (a:ℚ):=by
    rw[aQ];exact bj.symm
   have bK:y3=G t s (a:ℚ):=by
    rw[aR];exact bk.symm
   have aS:y3≠0:=by
    rw[bK];exact gK
   have bm:padicValRat p (1/y3)=-padicValRat p y3:=by
    rw[zd one_ne_zero aS,z1]
    ring
   have bn:C p (3*r1) (1/y3):=by
    rw[show 1/y3=1/G t s (a:ℚ) by rw[bK]]
    exact gL
   have cF:0<padicValRat p (1/y3):=by
    rcases bn with h0 | F
    ·exact absurd h0 (one_div_ne_zero aS)
    ·linarith[aO]
   have cG:padicValRat p y3<0:=by
    linarith[bm,cF]
   have cH:=au h3
   rcases a2 (p:=p) a b cH with
    ⟨bo,bp,rr,gF,gG,cI⟩ | ⟨bo,bp⟩
   ·have cJ:3*r1≤padicValRat p (1/y3):=by
     rcases bn with h0 | F
     ·exact absurd h0 (one_div_ne_zero aS)
     ·exact F
    have gI:r1≤rr:=by linarith[cJ,bm,cI]
    have gH:padicValRat p x3-padicValRat p y3=rr:=by linarith
    have aj:x≠0:=by
     intro h0;rw[h0,z0] at j;linarith
    have bH:padicValRat p x-padicValRat p y=r1:=by
     rw[←cK,zd aj hy]
    have hr1le:(r:ℤ)≤r1:=by linarith
    exact bv p r h3 bo (by linarith)
   ·linarith[bp,cG]
 exact ⟨cE,aP⟩
lemma dd {a b:ℤ} {x1 y1:ℚ} {h1:(S a b).Nonsingular x1 y1}
  {x2 y2:ℚ} {h2:(S a b).Nonsingular x2 y2}
  (hx:x1=x2) (hy:y1=y2):
  some x1 y1 h1=some x2 y2 h2:=by
 subst hx
 subst hy
 rfl
lemma de
  (a b:ℤ) (p:ℕ)[Fact p.Prime] (r:ℕ)
  {P Q:(S a b).Point}
  (hP:e a b p r P)
  (hQ:e a b p r Q):
  e a b p r (P+Q)∧
   C p (3*(r:ℤ))
    (T a b (P+Q)-T a b P-T a b Q):=by
 rcases hP with dF | ⟨x1,y1,h1,bL,aE,bi⟩
 ·subst P
  refine ⟨?_,?_⟩
  ·change e a b p r
    ((0:(S a b).Point)+Q)
   rw[zero_add]
   exact hQ
  ·unfold C
   left
   change T a b ((0:(S a b).Point)+Q)-
     T a b (0:(S a b).Point)-T a b Q=0
   rw[zero_add]
   change T a b Q-T a b zero-T a b Q=0
   rw[tzero]
   ring
 ·rcases hQ with cN | ⟨x2,y2,h2,gO,cO,dG⟩
  ·subst Q
   refine ⟨?_,?_⟩
   ·change e a b p r
     (P+(0:(S a b).Point))
    rw[add_zero]
    exact Or.inr ⟨x1,y1,h1,bL,aE,bi⟩
   ·unfold C
    left
    change T a b (P+(0:(S a b).Point))-
      T a b P-T a b (0:(S a b).Point)=0
    rw[add_zero]
    change T a b P-T a b P-T a b zero=0
    rw[tzero]
    ring
  ·have hP_eq:P=.some x1 y1 h1:=bL
   have hQ_eq:Q=.some x2 y2 h2:=gO
   subst P
   subst Q
   have cv:=au h1
   have cw:=au h2
   obtain ⟨r1,aO,V,bl,bb,af,M,heps1⟩:=
    a3 a b p cv aE
   obtain ⟨r2,bF,ae,gP,ap,I,O,heps2⟩:=
    a3 a b p cw cO
   have bH:padicValRat p x1-padicValRat p y1=r1:=by
    rw[←bb,zd bl V]
   have hdiff2:padicValRat p x2-padicValRat p y2=r2:=by
    rw[←ap,zd gP ae]
   have cD:(r:ℤ)≤r1:=by linarith
   have hrle2:(r:ℤ)≤r2:=by linarith
   by_cases hx:x1=x2
   ·rcases Y_eq_of_X_eq h1.1 h2.1 hx with hy | hy
    ·have dH:some x2 y2 h2=some x1 y1 h1:=
      dd (a:=a) (b:=b) hx.symm hy.symm
     have bI:=ef a b p (r:=r) h1 aE bi
     refine ⟨?_,?_⟩
     ·rw[dH];exact bI.1
     ·rw[dH]
      exact bI.2
    ·have hy_neg:y1=-y2:=by
      simpa[aF] using hy
     have dI:some x1 y1 h1+
       some x2 y2 h2=.zero:=
      add_of_Y_eq hx hy
     have gQ:some x2 y2 h2=
      -some x1 y1 h1:=by
      have bq:x2=x1:=hx.symm
      have br:y2=-y1:=by linarith
      rw[neg_some]
      exact dd (a:=a) (b:=b) bq (by
       rw[aF];exact br)
     have gR:T a b (some x2 y2 h2)=
      -T a b (some x1 y1 h1):=by
      rw[gQ,ee]
     refine ⟨Or.inl dI,?_⟩
     unfold C
     left
     rw[dI,tzero,gR]
     ring
   ·have dJ:x1≠x2:=hx
    by_cases ab:r1≤r2
    ·exact dc a b p (r:=r) h1 h2 aE cO
      bi dG dJ aO bF ab bb af ap I
    ·have gS:r2≤r1:=le_of_lt (lt_of_not_ge ab)
     have dK:=dc a b p (r:=r) h2 h1 cO aE
      dG bi (Ne.symm dJ) bF aO gS ap I bb af
     refine ⟨?_,?_⟩
     ·simpa[add_comm] using dK.1
     ·have hc:=dK.2
      rw[show some x2 y2 h2+some x1 y1 h1=
        some x1 y1 h1+some x2 y2 h2 by
       rw[add_comm]] at hc
      exact aG p hc (by ring)
lemma df (a b:ℤ) (p:ℕ)[Fact p.Prime] (r:ℕ)
  {P:(S a b).Point} (hP:e a b p r P) (k:ℕ):
  e a b p r (k•P):=by
 induction k with
 | zero=>
  change e a b p r (0:(S a b).Point)
  change e a b p r zero
  exact ed a b p r
 | succ k ih=>
  rw[succ_nsmul]
  exact(de a b p r ih hP).1
lemma eg (a b:ℤ) (p:ℕ)[Fact p.Prime] (r:ℕ)
  {P:(S a b).Point} (hP:e a b p r P) (k:ℕ):
  C p (3*(r:ℤ))
   (T a b (k•P)-(k:ℚ)*T a b P):=by
 induction k with
 | zero=>
  unfold C
  left
  change T a b (0:(S a b).Point)-
    ((0:ℕ):ℚ)*T a b P=0
  change T a b zero-
    ((0:ℕ):ℚ)*T a b P=0
  rw[tzero]
  ring
 | succ k ih=>
  have gT:e a b p r (k•P):=
   df a b p r hP k
  have bQ:=de a b p r gT hP
  have aP:=bQ.2
  have f:=H p aP ih
  have gU:
    (T a b (k•P+P)-T a b (k•P)-T a b P)+
     (T a b (k•P)-(k:ℚ)*T a b P)=
    T a b ((k+1)•P)-((k+1:ℕ):ℚ)*T a b P:=by
   rw[succ_nsmul]
   push_cast
   ring
  exact aG p f gU
lemma eh
  (a b:ℤ) (p:ℕ)[Fact p.Prime]
  {P:(S a b).Point}
  (hP:e a b p 1 P) (aq:P≠0)
  {ℓ:ℕ} (hℓ:ℓ.Prime) (cP:ℓ•P=0):False:=by
 rcases hP with dF | ⟨x,y,h,bL,j,bB⟩
 ·exact aq dF
 ·have hP':P=some x y h:=bL
  subst P
  have J:=au h
  obtain ⟨r,aI,hy,hx,aA,aK,dC,dD⟩:=
   a3 a b p J j
  have v:1/y=(x/y)^3+(a:ℚ)*(x/y)*(1/y)^2+
    (b:ℚ)*(1/y)^3:=dC
  have aD:padicValRat p x-padicValRat p y=r:=by
   rw[←aA,zd hx hy]
  have gV:(1:ℤ)≤r:=by linarith
  let sN:ℕ:=r.toNat
  have dL:(sN:ℤ)=r:=Int.toNat_of_nonneg (le_of_lt aI)
  have gW:e a b p sN (some x y h):=
   bv p sN h j (by rw[dL];linarith)
  have aP:=eg a b p sN gW ℓ
  have gX:C p (3*(sN:ℤ))
    (T a b (0:(S a b).Point)-
     (ℓ:ℚ)*T a b (some x y h)):=by
   have hc:=aP
   rw[cP] at hc
   exact hc
  have gY:C p (3*r)
    (-((ℓ:ℚ)*T a b (some x y h))):=by
   have hc:=gX
   rw[dL] at hc
   have hq:T a b (0:(S a b).Point)-
     (ℓ:ℚ)*T a b (some x y h)=
    -((ℓ:ℚ)*T a b (some x y h)):=by
    change T a b zero-
     (ℓ:ℚ)*T a b (some x y h)=_
    rw[tzero]
    ring
   exact aG p hc hq
  have dM:T a b (some x y h)≠0:=by
   rw[tsome]
   exact div_ne_zero hx hy
  have hℓQne:(ℓ:ℚ)≠0:=by exact_mod_cast hℓ.ne_zero
  have gZ:-((ℓ:ℚ)*T a b (some x y h))≠0:=
   neg_ne_zero.mpr (mul_ne_zero hℓQne dM)
  rcases gY with cQ | F
  ·exact gZ cQ
  ·have g0:padicValRat p (T a b (some x y h))=r:=by
    rw[tsome];exact aA
   have g1:padicValRat p
     (-((ℓ:ℚ)*T a b (some x y h)))=
     padicValRat p (ℓ:ℚ)+r:=by
    rw[padicValRat.neg,
     zm hℓQne dM,g0]
   have hvℓ_le1:padicValRat p (ℓ:ℚ)≤1:=by
    have U:p.Prime:=Fact.out
    by_cases hℓp:ℓ=p
    ·subst ℓ
     rw[padicValRat.self U.one_lt]
    ·have g2:¬ p∣ℓ:=by
      intro bX
      rcases hℓ.eq_one_or_self_of_dvd p bX with g3 | g4
      ·exact U.ne_one g3
      ·exact hℓp g4.symm
     have g5:padicValRat p (ℓ:ℚ)=0:=by
      rw[padicValRat.of_nat]
      have bP:= multiplicity_eq_zero_of_not_dvd g2
      rw[bP]
      simp
     rw[g5]
     norm_num
   linarith[F,g1,hvℓ_le1,gV]
lemma ei
  (a b:ℤ) (p:ℕ)[Fact p.Prime]
  {P:(S a b).Point}
  (hP:e a b p 1 P) (aq:P≠0):
  ∀ n:ℕ,0<n→n•P≠0:=by
 classical
 intro n hn cP
 let prop:ℕ→Prop:=fun k=>0<k∧k•P=0
 have cR:∃ k,prop k:=⟨n,hn,cP⟩
 let m:ℕ:=Nat.find cR
 have g6:prop m:=Nat.find_spec cR
 obtain ⟨dN,cS⟩:=g6
 have g7:m≠1:=by
  intro g8
  rw[g8,one_nsmul] at cS
  exact aq cS
 obtain ⟨ℓ,hℓprime,hℓbu⟩:=Nat.exists_prime_and_dvd g7
 let Q:(S a b).Point:=(m/ℓ)•P
 have g9:ℓ•Q=0:=by
  dsimp[Q]
  calc
   ℓ•((m/ℓ)•P)=((m/ℓ)*ℓ)•P:=by
    rw[mul_nsmul]
   _= m•P:=by rw[Nat.div_mul_cancel hℓbu]
   _=0:=cS
 have hf:e a b p 1 Q:=
  df a b p 1 hP (m/ℓ)
 have hℓpos:0<ℓ:=hℓprime.pos
 have hℓle:ℓ≤ m:=Nat.le_of_dvd dN hℓbu
 have hg:0< m/ℓ:=Nat.div_pos hℓle hℓpos
 have hi:m/ℓ< m:=Nat.div_lt_self dN hℓprime.one_lt
 have hj:Q≠0:=by
  intro cN
  have ho:prop (m/ℓ):=⟨hg,by dsimp[Q] at cN;exact cN⟩
  exact(Nat.find_min cR hi) ho
 exact eh a b p hf hj hℓprime g9
lemma dg (q:ℚ)
  (h:∀ p:ℕ,p.Prime→0≤padicValRat p q):q.den=1:=by
 have ba:q.den.factorization=0:=by
  ext p
  by_cases hp:p.Prime
  ·have:Fact p.Prime:=⟨hp⟩
   exact bM (p:=p) hp (h p hp)
  ·exact Nat.factorization_eq_zero_of_not_prime _ hp
 have av:=Nat.prod_factorization_pow_eq_self (Rat.den_ne_zero q)
 rw[ba] at av
 simpa using av.symm
lemma dh (a b:ℤ) {x y:ℚ}
  (h:(S a b).Nonsingular x y)
  (a1:∃ n:ℕ,0<n∧n•(some x y h)=0):
  ∃ X Y:ℤ,x=(X:ℚ)∧y=(Y:ℚ):=by
 have J:=au h
 have dO:∀ p:ℕ,p.Prime→0≤padicValRat p x:=by
  intro p hp
  have:Fact p.Prime:=⟨hp⟩
  by_contra F
  push Not at F
  obtain ⟨r,aI,hy,hx,aA,aK,v,dD⟩:=
   a3 a b p J F
  have aD:padicValRat p x-padicValRat p y=r:=by
   rw[←aA,zd hx hy]
  have ah:(1:ℤ)≤r:=by omega
  have hw:(1:ℤ)≤padicValRat p x-padicValRat p y:=by
   rw[aD];exact ah
  have hC:e a b p 1 (some x y h):=
   bv p 1 h F (by simpa using hw)
  have aq:some x y h≠0:=some_ne_zero h
  obtain ⟨n,hE,hF⟩:=a1
  exact ei a b p hC aq n hE hF
 have hG:∀ p:ℕ,p.Prime→0≤padicValRat p y:=by
  intro p hp
  have:Fact p.Prime:=⟨hp⟩
  rcases a2 (p:=p) a b J with ay | bx
  ·linarith[dO p hp,ay.1]
  ·exact bx.2
 have hH:=dg x dO
 have hI:=dg y hG
 refine ⟨x.num,y.num,?_,?_⟩
 ·have bq:=Rat.num_div_den x
  rw[hH] at bq
  simpa using bq.symm
 ·have br:=Rat.num_div_den y
  rw[hI] at br
  simpa using br.symm
theorem ej (a b:ℤ)
  {P:(S a b).Point}
  (a1:∃ n:ℕ,0<n∧n•P=0):
  P=.zero∨
   ∃ (x y:ℚ) (h:(S a b).Nonsingular x y) (X Y:ℤ),
    P=.some x y h∧x=(X:ℚ)∧y=(Y:ℚ)∧
     (Y=0∨Y^2∣4*a^3+27*b^2):=by
 cases P with
 | zero=>exact Or.inl rfl
 | some x y h=>
  right
  obtain ⟨X,Y,hx,hy⟩:=dh a b h a1
  subst x
  subst y
  let P0:(S a b).Point:=.some (X:ℚ) (Y:ℚ) h
  have hJ:∃ n:ℕ,0<n∧n•P0=0:=by
   obtain ⟨n,hn,hk⟩:=a1
   exact ⟨n,hn,by simpa[P0] using hk⟩
  have hK:∃ n:ℕ,0<n∧n•(P0+P0)=0:=by
   obtain ⟨n,hn,hk⟩:=hJ
   refine ⟨n,hn,?_⟩
   rw[nsmul_add,hk,add_zero]
  refine ⟨(X:ℚ),(Y:ℚ),h,X,Y,rfl,rfl,rfl,?_⟩
  by_cases dP:P0+P0=0
  ·left
   by_contra hL
   have cL:(Y:ℚ)≠(S a b).negY (X:ℚ) (Y:ℚ):=by
    rw[aF]
    intro hh
    have aH:(Y:ℚ)=0:=by linarith
    exact hL (by exact_mod_cast aH)
   have an:=add_self_of_Y_ne (W:=S a b)
    (h₁:=h) cL
   have cT:P0+P0=.zero:=dP
   dsimp[P0] at cT
   rw[an] at cT
   exact some_ne_zero _ cT
  ·cases cU:P0+P0 with
   | zero=>exact absurd cU dP
   | some x2 y2 h2=>
    have hM:∃ n:ℕ,0<n∧
      n•(some x2 y2 h2)=0:=by
     obtain ⟨n,hn,hk⟩:=hK
     rw[cU] at hk
     exact ⟨n,hn,hk⟩
    obtain ⟨X2,Y2,bA,ae⟩:=dh a b h2 hM
    subst x2
    subst y2
    have a5:some (X:ℚ) (Y:ℚ) h+
      some (X:ℚ) (Y:ℚ) h=
      some (X2:ℚ) (Y2:ℚ) h2:=by
     simpa[P0] using cU
    exact dU a b X Y X2 Y2 h h2 a5
theorem nagell_lutz (a b:ℤ) {x y:ℚ}
  (h:(S a b).Nonsingular x y)
  (a1:∃ n:ℕ,0<n∧n•(some x y h)=0):
  ∃ X Y:ℤ,x=(X:ℚ)∧y=(Y:ℚ)∧
   (Y=0∨Y^2∣4*a^3+27*b^2):=by
 have hO:=ej a b
  (P:=some x y h) a1
 rcases hO with cQ | ⟨x',y',h',X,Y,hT,bq,br,hU⟩
 ·exact absurd cQ (some_ne_zero h)
 ·obtain ⟨hV,hW⟩:=a4 hT
  subst x'
  subst y'
  exact ⟨X,Y,hV,hW,hU⟩
end ECDLP.NagellLutz
