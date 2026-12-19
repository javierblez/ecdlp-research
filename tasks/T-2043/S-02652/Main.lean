import Mathlib
open Polynomial
namespace FoldReturn
section Setup
variable {p:ℕ} [Fact (Nat.Prime p)]
abbrev Kp (p:ℕ) [Fact (Nat.Prime p)]:Type:=AlgebraicClosure (ZMod p)
noncomputable def mu (p:ℕ) [Fact (Nat.Prime p)] (A:ℕ):Finset (Kp p) :=
 Polynomial.nthRootsFinset A (1:Kp p)
lemma mm {A:ℕ} (hA:0 < A) {x:Kp p} :
   x ∈ mu p A ↔ x^A=1:=by
 unfold mu
 rw [Polynomial.mem_nthRootsFinset hA (1:Kp p)]
lemma cm (hp:7 < p) {A:ℕ} (hA:0 < A) (hAle:A ≤ 6):(mu p A).card=A:=by
 classical
 unfold mu
 let f:Polynomial (Kp p):=Polynomial.X^A - Polynomial.C (1:Kp p)
 have hAc:(A:Kp p) ≠ 0:=by
   intro h0
   have hd:p ∣ A:=(CharP.cast_eq_zero_iff (Kp p) p A).mp h0
   have hle:p ≤ A:=Nat.le_of_dvd (Nat.pos_of_ne_zero (by omega)) hd
   omega
 have hsep:f.Separable:=by
   exact @Polynomial.separable_X_pow_sub_C (Kp p) _ A (1:Kp p) hAc one_ne_zero
 have hnodup:f.roots.Nodup:=Polynomial.nodup_roots hsep
 have hsplits:f.Splits:=IsAlgClosed.splits f
 have hcardroots:f.roots.card=f.natDegree:=(Polynomial.splits_iff_card_roots).mp hsplits
 have hdeg:f.natDegree=A:=by
   have h:=Polynomial.natDegree_X_pow_sub_C (R:=Kp p) (n:=A) (1:Kp p)
   exact h
 have hfne:f ≠ 0:=by
   intro h0
   rw [h0] at hdeg
   simp at hdeg
   omega
 have hroot:∀ x:Kp p,x ∈ f.roots ↔ x^A=1:=by
   intro x
   rw [Polynomial.mem_roots hfne]
   unfold f
   rw [Polynomial.IsRoot,Polynomial.eval_sub,Polynomial.eval_pow,Polynomial.eval_X,Polynomial.eval_C]
   constructor
   · intro h
     linear_combination h
   · intro h
     linear_combination h
 have hset:Polynomial.nthRootsFinset A (1:Kp p)=f.roots.toFinset:=by
   ext x
   rw [Polynomial.mem_nthRootsFinset hA (1:Kp p)]
   simp only [Multiset.mem_toFinset]
   rw [hroot x]
 rw [hset,Multiset.toFinset_card_of_nodup hnodup,hcardroots,hdeg]
end Setup
section FieldFacts
variable {K:Type*} [Field K]
def cl2 (u v:K):Prop:=v*u=1 ∧ 1+v=0
def cl3 (u v:K):Prop:=v*(u+1)+1=0
noncomputable def cp2 (U:Finset K):Finset (K × K):=by
 classical
 exact (U.product U).filter (fun q=>cl2 q.1 q.2)
noncomputable def cp3 (U:Finset K):Finset (K × K):=by
 classical
 exact (U.product U).filter (fun q=>cl3 q.1 q.2)
lemma mem_cp2 {U:Finset K} {q:K × K} :
   q ∈ cp2 U ↔ q.1 ∈ U ∧ q.2 ∈ U ∧ cl2 q.1 q.2:=by
 classical
 simp [cp2,and_assoc]
lemma mem_cp3 {U:Finset K} {q:K × K} :
   q ∈ cp3 U ↔ q.1 ∈ U ∧ q.2 ∈ U ∧ cl3 q.1 q.2:=by
 classical
 simp [cp3,and_assoc]
lemma cl2_iff (u v:K):cl2 u v ↔ u=-1 ∧ v=-1:=by
 unfold cl2
 constructor
 · rintro ⟨hvu,hv⟩
   have hv':v=-1:=by linear_combination hv
   subst hv'
   have hu':u=-1:=by linear_combination -hvu
   exact ⟨hu',rfl⟩
 · rintro ⟨rfl,rfl⟩
   constructor <;> ring
lemma cp2_card_of_mem (U:Finset K) (h:(-1:K) ∈ U) :
   (cp2 U).card=1:=by
 classical
 have hset:cp2 U={((-1:K),(-1:K))}:=by
   ext q
   rw [mem_cp2]
   simp only [Finset.mem_singleton]
   constructor
   · rintro ⟨h1,h2,hc⟩
     have hc':=(cl2_iff q.1 q.2).mp hc
     exact Prod.ext hc'.1 hc'.2
   · rintro rfl
     exact ⟨h,h,(cl2_iff (-1) (-1)).mpr ⟨rfl,rfl⟩⟩
 rw [hset]
 simp
lemma cp2_card_of_not_mem (U:Finset K) (h:(-1:K) ∉ U) :
   (cp2 U).card=0:=by
 classical
 rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
 intro q hq
 rw [mem_cp2] at hq
 have hq1:q.1=-1:=((cl2_iff q.1 q.2).mp hq.2.2).1
 exact h (hq1 ▸ hq.1)
lemma sq1 {x:K} (h:x^2=1):x=1 ∨ x=-1:=by
 have h':(x - 1)*(x+1)=0:=by linear_combination h
 rcases mul_eq_zero.mp h' with h1 | h2
 · left
   linear_combination h1
 · right
   linear_combination h2
lemma q3 {x:K} (h:x^3=1):x=1 ∨ x^2+x+1=0:=by
 have h':(x - 1)*(x^2+x+1)=0:=by linear_combination h
 rcases mul_eq_zero.mp h' with h1 | h2
 · left
   linear_combination h1
 · right
   exact h2
lemma q3n {x:K} (h:x^3=-1):x=-1 ∨ x^2 - x+1=0:=by
 have h':(x+1)*(x^2 - x+1)=0:=by linear_combination h
 rcases mul_eq_zero.mp h' with h1 | h2
 · left
   linear_combination h1
 · right
   exact h2
lemma f6 {x:K} (h:x^6=1):x^3=1 ∨ x^3=-1:=by
 have h':(x^3 - 1)*(x^3+1)=0:=by linear_combination h
 rcases mul_eq_zero.mp h' with h1 | h2
 · left
   linear_combination h1
 · right
   linear_combination h2
lemma f4 {x:K} (h:x^4=1):x=1 ∨ x=-1 ∨ x^2=-1:=by
 have h':(x^2 - 1)*(x^2+1)=0:=by linear_combination h
 rcases mul_eq_zero.mp h' with h1 | h2
 · have h2':x^2=1:=by linear_combination h1
   rcases sq1 h2' with rfl | rfl
   · left; rfl
   · right; left; rfl
 · right; right; linear_combination h2
lemma qa {u:K} (h:u^2+u+1=0):u^3=1:=by
 linear_combination (u - 1)*h
lemma cs {u:K} (h:u^2+u+1=0):cl3 u u:=by
 unfold cl3
 linear_combination h
end FieldFacts
section Characteristic
variable {p:ℕ} [Fact (Nat.Prime p)] {K:Type*} [Field K] [CharP K p]
lemma c3n (hp:7 < p):(3:K) ≠ 0:=by
 intro h
 have hd:p ∣ 3:=(CharP.cast_eq_zero_iff K p 3).mp h
 have hle:p ≤ 3:=Nat.le_of_dvd (by norm_num) hd
 omega
lemma c5n (hp:7 < p):(5:K) ≠ 0:=by
 intro h
 have hd:p ∣ 5:=(CharP.cast_eq_zero_iff K p 5).mp h
 have hle:p ≤ 5:=Nat.le_of_dvd (by norm_num) hd
 omega
lemma c9n (hp:7 < p):(9:K) ≠ 0:=by
 intro h
 have hd:p ∣ 9:=(CharP.cast_eq_zero_iff K p 9).mp h
 have hle:p ≤ 9:=Nat.le_of_dvd (by norm_num) hd
 have hpp:Nat.Prime p:=Fact.out
 have hp9:p ≤ 9:=hle
 interval_cases p <;> solve | norm_num at hd | exact absurd hpp (by decide)
lemma c15n (hp:7 < p):(15:K) ≠ 0:=by
 intro h
 have hd:p ∣ 15:=(CharP.cast_eq_zero_iff K p 15).mp h
 have hle:p ≤ 15:=Nat.le_of_dvd (by norm_num) hd
 have hpp:Nat.Prime p:=Fact.out
 have hp15:p ≤ 15:=hle
 interval_cases p <;> solve | norm_num at hd | exact absurd hpp (by decide)
lemma c63n (hp:7 < p):(63:K) ≠ 0:=by
 intro h
 have hd:p ∣ 63:=(CharP.cast_eq_zero_iff K p 63).mp h
 have hle:p ≤ 63:=Nat.le_of_dvd (by norm_num) hd
 have hpp:Nat.Prime p:=Fact.out
 have hp63:p ≤ 63:=hle
 interval_cases p <;> solve | norm_num at hd | exact absurd hpp (by decide)
lemma c756n (hp:7 < p):(756:K) ≠ 0:=by
 intro h
 have hprod:(28:K)*(27:K)=0:=by
   have h756:(756:K)=(28:K)*(27:K):=by norm_num
   rw [h756] at h
   exact h
 rcases mul_eq_zero.mp hprod with h28 | h27
 · have hd:p ∣ 28:=(CharP.cast_eq_zero_iff K p 28).mp h28
   have hle:p ≤ 28:=Nat.le_of_dvd (by norm_num) hd
   have hpp:Nat.Prime p:=Fact.out
   have hp28:p ≤ 28:=hle
   interval_cases p <;> solve | norm_num at hd | exact absurd hpp (by decide)
 · have hd:p ∣ 27:=(CharP.cast_eq_zero_iff K p 27).mp h27
   have hle:p ≤ 27:=Nat.le_of_dvd (by norm_num) hd
   have hpp:Nat.Prime p:=Fact.out
   have hp27:p ≤ 27:=hle
   interval_cases p <;> solve | norm_num at hd | exact absurd hpp (by decide)
end Characteristic
section Closure
variable {p:ℕ} [Fact (Nat.Prime p)]
lemma cl3_none_two (hp:7 < p) {u v:Kp p} (hu:u^2=1) (hv:v^2=1) :
   ¬ cl3 u v:=by
 intro hc
 have h3:=c3n (K:=Kp p) hp
 rcases sq1 hu with rfl | rfl
 · rcases sq1 hv with rfl | rfl
   · unfold cl3 at hc
     have h3z:(3:Kp p)=0:=by linear_combination hc
     exact h3 h3z
   · unfold cl3 at hc
     have h1:(1:Kp p)=0:=by linear_combination -hc
     exact absurd h1 one_ne_zero
 · unfold cl3 at hc
   have h1:(1:Kp p)=0:=by linear_combination hc
   exact absurd h1 one_ne_zero
lemma cl3_three_aux (hp:7 < p) {u v:Kp p} (hu:u^3=1) (hv:v^3=1)
   (hc:cl3 u v):u=v ∧ u^2+u+1=0:=by
 have h9:=c9n (K:=Kp p) hp
 rcases q3 hu with rfl | hu2
 · have h2v:(2:Kp p)*v=-1:=by
     unfold cl3 at hc
     linear_combination hc
   have hpow:((2:Kp p)*v)^3=-1:=by
     rw [h2v]
     ring
   have h8:(8:Kp p)*v^3=-1:=by linear_combination hpow
   rw [hv] at h8
   have h9z:(9:Kp p)=0:=by linear_combination h8
   exact absurd h9z h9
 · have hu1:u+1=-u^2:=by linear_combination hu2
   have hc':v*(-u^2)+1=0:=by
     unfold cl3 at hc
     rw [hu1] at hc
     exact hc
   have hvm:v*u^2=1:=by linear_combination -hc'
   have hum:u*u^2=1:=by linear_combination hu
   have hzero:(v - u)*u^2=0:=by linear_combination hvm - hum
   have hune:u ≠ 0:=by
     intro h0
     rw [h0] at hu
     norm_num at hu
   have hu2ne:u^2 ≠ 0:=pow_ne_zero 2 hune
   have hveq:v - u=0:=(mul_eq_zero.mp hzero).resolve_right hu2ne
   constructor
   · linear_combination -hveq
   · exact hu2
lemma cl3_none_four (hp:7 < p) {u v:Kp p} (hu:u^4=1) (hv:v^4=1) :
   ¬ cl3 u v:=by
 intro hc
 have h5:=c5n (K:=Kp p) hp
 have h15:=c15n (K:=Kp p) hp
 rcases f4 hu with rfl | rfl | hu2
 · have h2v:(2:Kp p)*v=-1:=by
     unfold cl3 at hc
     linear_combination hc
   have hpow:((2:Kp p)*v)^4=1:=by
     rw [h2v]
     ring
   have h16:(16:Kp p)*v^4=1:=by linear_combination hpow
   rw [hv] at h16
   have h15z:(15:Kp p)=0:=by linear_combination h16
   exact absurd h15z h15
 · unfold cl3 at hc
   have h1:(1:Kp p)=0:=by linear_combination hc
   exact absurd h1 one_ne_zero
 · rcases f4 hv with rfl | rfl | hv2
   · unfold cl3 at hc
     have hu_eq:u=-2:=by linear_combination hc
     rw [hu_eq] at hu2
     have h5z:(5:Kp p)=0:=by linear_combination hu2
     exact absurd h5z h5
   · unfold cl3 at hc
     have hu0:u=0:=by linear_combination -hc
     rw [hu0] at hu2
     have h1:(1:Kp p)=0:=by linear_combination hu2
     exact absurd h1 one_ne_zero
   · have hvm:v*(u+1)=-1:=by
       unfold cl3 at hc
       linear_combination hc
     have hsq:(v*(u+1))^2=1:=by
       rw [hvm]
       ring
     have hsq':v^2*(u+1)^2=1:=by linear_combination hsq
     rw [hv2] at hsq'
     have hu1sq:(u+1)^2=-1:=by linear_combination -hsq'
     have h2u:(2:Kp p)*u=-1:=by linear_combination hu1sq - hu2
     have hpow:((2:Kp p)*u)^2=1:=by
       rw [h2u]
       ring
     have h4:(4:Kp p)*u^2=1:=by linear_combination hpow
     rw [hu2] at h4
     have h5z:(5:Kp p)=0:=by linear_combination -h4
     exact absurd h5z h5
lemma cl3_six_aux (hp:7 < p) {u v:Kp p} (hu:u^6=1) (hv:v^6=1)
   (hc:cl3 u v):u=v ∧ u^2+u+1=0:=by
 have h63:=c63n (K:=Kp p) hp
 have h756:=c756n (K:=Kp p) hp
 rcases f6 hu with hu3 | hu3
 · rcases q3 hu3 with rfl | hu2
   · have h2v:(2:Kp p)*v=-1:=by
       unfold cl3 at hc
       linear_combination hc
     have hpow:((2:Kp p)*v)^6=1:=by
       rw [h2v]
       ring
     have h64:(64:Kp p)*v^6=1:=by linear_combination hpow
     rw [hv] at h64
     have h63z:(63:Kp p)=0:=by linear_combination h64
     exact absurd h63z h63
   · have hu1:u+1=-u^2:=by linear_combination hu2
     have hc':v*(-u^2)+1=0:=by
       unfold cl3 at hc
       rw [hu1] at hc
       exact hc
     have hvm:v*u^2=1:=by linear_combination -hc'
     have hum:u*u^2=1:=by linear_combination hu3
     have hzero:(v - u)*u^2=0:=by linear_combination hvm - hum
     have hune:u ≠ 0:=by
       intro h0
       rw [h0] at hu3
       norm_num at hu3
     have hu2ne:u^2 ≠ 0:=pow_ne_zero 2 hune
     have hveq:v - u=0:=(mul_eq_zero.mp hzero).resolve_right hu2ne
     constructor
     · linear_combination -hveq
     · exact hu2
 · rcases q3n hu3 with rfl | hu2
   · unfold cl3 at hc
     have h1:(1:Kp p)=0:=by linear_combination hc
     exact absurd h1 one_ne_zero
   · have hrel:(u+1)*(2 - u)=3:=by linear_combination -hu2
     have hvc:v*(u+1)=-1:=by
       unfold cl3 at hc
       linear_combination hc
     have h3v:(3:Kp p)*v=u - 2:=by
       linear_combination -(v)*hrel+(2 - u)*hvc
     have hcube:(u - 2)^2=-3*u^2:=by linear_combination 4*hu2
     have hsix:(u - 2)^6=-27:=by
       have h1:(u - 2)^6=((u - 2)^2)^3:=by ring
       rw [h1,hcube]
       have h2:(-3*u^2)^3=-27*(u^2)^3:=by ring
       rw [h2]
       have h3:(u^2)^3=u^6:=by ring
       rw [h3,hu]
       norm_num
     have hpow:((3:Kp p)*v)^6=(u - 2)^6:=by rw [h3v]
     have h729:(729:Kp p)=(u - 2)^6:=by
       rw [← hpow]
       have h4:(3*v)^6=729*v^6:=by ring
       rw [h4,hv]
       norm_num
     rw [hsix] at h729
     have h756z:(756:Kp p)=0:=by linear_combination h729
     exact absurd h756z h756
lemma cp3_two_card (hp:7 < p):(cp3 (mu p 2)).card=0:=by
 classical
 rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
 intro q hq
 rw [mem_cp3] at hq
 rcases q with ⟨u,v⟩
 have hu:u^2=1:=(mm (by norm_num:(0:ℕ) < 2)).mp hq.1
 have hv:v^2=1:=(mm (by norm_num:(0:ℕ) < 2)).mp hq.2.1
 exact cl3_none_two hp hu hv hq.2.2
lemma cp3_four_card (hp:7 < p):(cp3 (mu p 4)).card=0:=by
 classical
 rw [Finset.card_eq_zero,Finset.eq_empty_iff_forall_notMem]
 intro q hq
 rw [mem_cp3] at hq
 rcases q with ⟨u,v⟩
 have hu:u^4=1:=(mm (by norm_num:(0:ℕ) < 4)).mp hq.1
 have hv:v^4=1:=(mm (by norm_num:(0:ℕ) < 4)).mp hq.2.1
 exact cl3_none_four hp hu hv hq.2.2
noncomputable def ds (p:ℕ) [Fact (Nat.Prime p)]:Finset (Kp p × Kp p):=by
 classical
 exact ((mu p 3).erase 1).image (fun u=>(u,u))
lemma ds_card (hp:7 < p):(ds p).card=2:=by
 classical
 unfold ds
 rw [Finset.card_image_of_injective _ (fun a b h=>congrArg Prod.fst h)]
 rw [Finset.card_erase_of_mem]
 · rw [cm hp (A:=3) (by norm_num) (by norm_num)]
 · rw [mm (by norm_num:(0:ℕ) < 3)]
   norm_num
lemma cp3_three_eq (hp:7 < p) :
   cp3 (mu p 3)=ds p:=by
 classical
 ext q
 rcases q with ⟨u,v⟩
 constructor
 · intro hq
   rw [mem_cp3] at hq
   rcases hq with ⟨hu,hv,hc⟩
   have hu3:u^3=1:=(mm (by norm_num:(0:ℕ) < 3)).mp hu
   have hv3:v^3=1:=(mm (by norm_num:(0:ℕ) < 3)).mp hv
   have h:=cl3_three_aux hp hu3 hv3 hc
   have hne1:u ≠ 1:=by
     intro h1
     rw [h1] at h
     have h3z:(3:Kp p)=0:=by linear_combination h.2
     exact absurd h3z (c3n (K:=Kp p) hp)
   have hmem3:u ∈ mu p 3:=by
     rw [mm (by norm_num:(0:ℕ) < 3)]
     exact qa h.2
   have hmemE:u ∈ (mu p 3).erase 1:=by
     rw [Finset.mem_erase]
     exact ⟨hne1,hmem3⟩
   have hpair:(u,u)=(u,v):=by
     rw [Prod.mk.injEq]
     exact ⟨rfl,h.1⟩
   unfold ds
   rw [Finset.mem_image]
   exact ⟨u,hmemE,hpair⟩
 · intro hq
   unfold ds at hq
   rw [Finset.mem_image] at hq
   rcases hq with ⟨w,hwE,hpair⟩
   rw [Finset.mem_erase] at hwE
   rcases hwE with ⟨hw1,hwmem⟩
   have hw3:w^3=1:=(mm (by norm_num:(0:ℕ) < 3)).mp hwmem
   have hw2:w^2+w+1=0:=by
     rcases q3 hw3 with h1 | h
     · exact absurd h1 hw1
     · exact h
   rw [Prod.mk.injEq] at hpair
   rcases hpair with ⟨rfl,rfl⟩
   rw [mem_cp3]
   exact ⟨hwmem,hwmem,cs hw2⟩
lemma cp3_six_eq (hp:7 < p) :
   cp3 (mu p 6)=ds p:=by
 classical
 ext q
 rcases q with ⟨u,v⟩
 constructor
 · intro hq
   rw [mem_cp3] at hq
   rcases hq with ⟨hu,hv,hc⟩
   have hu6:u^6=1:=(mm (by norm_num:(0:ℕ) < 6)).mp hu
   have hv6:v^6=1:=(mm (by norm_num:(0:ℕ) < 6)).mp hv
   have h:=cl3_six_aux hp hu6 hv6 hc
   have hne1:u ≠ 1:=by
     intro h1
     rw [h1] at h
     have h3z:(3:Kp p)=0:=by linear_combination h.2
     exact absurd h3z (c3n (K:=Kp p) hp)
   have hmem3:u ∈ mu p 3:=by
     rw [mm (by norm_num:(0:ℕ) < 3)]
     exact qa h.2
   have hmemE:u ∈ (mu p 3).erase 1:=by
     rw [Finset.mem_erase]
     exact ⟨hne1,hmem3⟩
   have hpair:(u,u)=(u,v):=by
     rw [Prod.mk.injEq]
     exact ⟨rfl,h.1⟩
   unfold ds
   rw [Finset.mem_image]
   exact ⟨u,hmemE,hpair⟩
 · intro hq
   unfold ds at hq
   rw [Finset.mem_image] at hq
   rcases hq with ⟨w,hwE,hpair⟩
   rw [Finset.mem_erase] at hwE
   rcases hwE with ⟨hw1,hwmem⟩
   have hw3:w^3=1:=(mm (by norm_num:(0:ℕ) < 3)).mp hwmem
   have hw2:w^2+w+1=0:=by
     rcases q3 hw3 with h1 | h
     · exact absurd h1 hw1
     · exact h
   have hw6:w^6=1:=by
     have h6:w^6=(w^3)^2:=by ring
     rw [h6,hw3]
     norm_num
   have hmem6:w ∈ mu p 6:=by
     rw [mm (by norm_num:(0:ℕ) < 6)]
     exact hw6
   rw [Prod.mk.injEq] at hpair
   rcases hpair with ⟨rfl,rfl⟩
   rw [mem_cp3]
   exact ⟨hmem6,hmem6,cs hw2⟩
lemma cp3_three_card (hp:7 < p):(cp3 (mu p 3)).card=2:=by
 rw [cp3_three_eq hp]
 exact ds_card hp
lemma cp3_six_card (hp:7 < p):(cp3 (mu p 6)).card=2:=by
 rw [cp3_six_eq hp]
 exact ds_card hp
lemma cm_set (hp:7 < p) {A:ℕ} (hA:A ∈ ({2,3,4,6}:Finset ℕ)) :
   (mu p A).card=A:=by
 simp only [Finset.mem_insert,Finset.mem_singleton] at hA
 rcases hA with rfl | rfl | rfl | rfl
 · exact cm hp (by norm_num) (by norm_num)
 · exact cm hp (by norm_num) (by norm_num)
 · exact cm hp (by norm_num) (by norm_num)
 · exact cm hp (by norm_num) (by norm_num)
lemma cl2_counts_set (hp:7 < p) {A:ℕ} (hA:A ∈ ({2,3,4,6}:Finset ℕ)) :
   (cp2 (mu p A)).card=if (2 ∣ A) then 1 else 0:=by
 simp only [Finset.mem_insert,Finset.mem_singleton] at hA
 rcases hA with rfl | rfl | rfl | rfl
 · rw [if_pos (by norm_num)]
   apply cp2_card_of_mem
   rw [mm (by norm_num:(0:ℕ) < 2)]
   norm_num
 · rw [if_neg (by norm_num)]
   apply cp2_card_of_not_mem
   rw [mm (by norm_num:(0:ℕ) < 3)]
   rw [show (-1:Kp p)^3=-1 by norm_num]
   intro h
   have h2:(2:Kp p)=0:=by linear_combination -h
   have hd:p ∣ 2:=(CharP.cast_eq_zero_iff (Kp p) p 2).mp h2
   have hle:p ≤ 2:=Nat.le_of_dvd (by norm_num) hd
   omega
 · rw [if_pos (by norm_num)]
   apply cp2_card_of_mem
   rw [mm (by norm_num:(0:ℕ) < 4)]
   norm_num
 · rw [if_pos (by norm_num)]
   apply cp2_card_of_mem
   rw [mm (by norm_num:(0:ℕ) < 6)]
   norm_num
lemma cl3_counts_set (hp:7 < p) {A:ℕ} (hA:A ∈ ({2,3,4,6}:Finset ℕ)) :
   (cp3 (mu p A)).card=if (3 ∣ A) then 2 else 0:=by
 simp only [Finset.mem_insert,Finset.mem_singleton] at hA
 rcases hA with rfl | rfl | rfl | rfl <;> norm_num [cp3_two_card hp,cp3_three_card hp,cp3_four_card hp,cp3_six_card hp]
theorem census_universal (p:ℕ) [Fact (Nat.Prime p)] (hp:7 < p)
   {A:ℕ} (hA:A ∈ ({2,3,4,6}:Finset ℕ)) :
   (mu p A).card=A ∧
   (cp2 (mu p A)).card=(if (2 ∣ A) then 1 else 0) ∧
   (cp3 (mu p A)).card=(if (3 ∣ A) then 2 else 0):=by
 refine ⟨cm_set hp hA,cl2_counts_set hp hA,cl3_counts_set hp hA⟩
end Closure
end FoldReturn
