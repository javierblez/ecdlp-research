import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Data.Finset.Card
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.Ring
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod


namespace OrbitSix

variable {r : ℕ} [Fact r.Prime]

def positive (l : ZMod r) : Finset (ZMod r) := {1, l, l^2}

def multipliers (l : ZMod r) : Finset (ZMod r) :=
  positive l ∪ (positive l).image Neg.neg

theorem signed_powers (l x : ZMod r) (hl : l^2+l+1=0) :
    x ∈ multipliers l ↔ ∃ k : ℕ, x=l^k ∨ x= -(l^k) := by
  have cube : l^3=1 := by linear_combination (l-1)*hl
  have rot : ∀ t ∈ positive l, t*l ∈ positive l := by
    intro t ht
    simp only [positive, Finset.mem_insert, Finset.mem_singleton] at ht ⊢
    rcases ht with rfl | rfl | rfl
    · exact Or.inr (Or.inl (one_mul _))
    · exact Or.inr (Or.inr (pow_two _).symm)
    · exact Or.inl (by simpa only [pow_succ l 2] using cube)
  have hp : ∀ k : ℕ, l^k ∈ positive l := by
    intro k
    induction k with
    | zero => simp [positive]
    | succ k ih => simpa only [pow_succ] using rot _ ih
  have he : ∀ z ∈ positive l, ∃ k : ℕ, z=l^k := by
    intro z hz
    simp only [positive, Finset.mem_insert, Finset.mem_singleton] at hz
    rcases hz with rfl | rfl | rfl
    · exact ⟨0, (pow_zero _).symm⟩
    · exact ⟨1, (pow_one _).symm⟩
    · exact ⟨2,rfl⟩
  constructor
  · intro hx
    rcases Finset.mem_union.mp hx with h | h
    · obtain ⟨k,hk⟩ := he x h
      exact ⟨k,Or.inl hk⟩
    · obtain ⟨z,hz,rfl⟩ := Finset.mem_image.mp h
      obtain ⟨k,hk⟩ := he z hz
      exact ⟨k,Or.inr (congrArg Neg.neg hk)⟩
  · rintro ⟨k, h | h⟩
    · exact Finset.mem_union_left _ (h ▸ hp k)
    · exact Finset.mem_union_right _ (Finset.mem_image.mpr ⟨l^k,hp k,h.symm⟩)

theorem six (hr : 3 < r) (l : ZMod r) (hl : l^2+l+1=0) :
    (multipliers l).card = 6 := by
  have three : (3 : ZMod r) ≠ 0 := by
    change ((3 : ℕ) : ZMod r) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) hr) ((ZMod.natCast_eq_zero_iff 3 r).mp h)
  have two : (2 : ZMod r) ≠ 0 := by
    change ((2 : ℕ) : ZMod r) ≠ 0
    exact fun h => (Nat.not_dvd_of_pos_of_lt (by decide) (by omega : 2<r)) ((ZMod.natCast_eq_zero_iff 2 r).mp h)
  have cube : l^3=1 := by linear_combination (l-1)*hl
  have h1 : l ≠ 1 := by
    intro h
    apply three
    subst l
    linear_combination hl
  have hn : l ≠ 0 := by
    intro h
    simp [h] at cube
  have h2 : l^2 ≠ 1 := by
    intro h
    apply h1
    calc
      l = l^2*l := by rw [h, one_mul]
      _ = 1 := by simpa [pow_succ] using cube
  have hdiff : l^2 ≠ l := by
    intro h
    apply h1
    exact mul_left_cancel₀ hn (by simpa [pow_two] using (show l^2 = l*1 by simpa using h))
  have hcard : (positive l).card = 3 := by
    simp [positive, Ne.symm h1, Ne.symm h2, Ne.symm hdiff]
  have hc : ∀ x ∈ positive l, x^3 = 1 := by
    intro x hx
    simp only [positive, Finset.mem_insert, Finset.mem_singleton] at hx
    rcases hx with rfl | rfl | rfl
    · simp
    · exact cube
    · calc
        (l^2)^3 = (l^3)^2 := by ring
        _ = 1 := by rw [cube]; simp
  have hd : Disjoint (positive l) ((positive l).image Neg.neg) := by
    rw [Finset.disjoint_left]
    intro x hx hneg
    obtain ⟨y,hy,rfl⟩ := Finset.mem_image.mp hneg
    have hxy := hc (-y) hx
    have hy3 := hc y hy
    apply two
    linear_combination -(hxy+hy3)
  rw [multipliers, Finset.card_union_of_disjoint hd, Finset.card_image_of_injective _ neg_injective, hcard]

theorem units_card (hr : 3 < r) (l : ZMod r) (hl : l^2+l+1=0) :
    ((Finset.univ : Finset (ZMod r)ˣ).filter (fun u : (ZMod r)ˣ => (u : ZMod r) ∈ multipliers l)).card = 6 := by
  classical
  have hn : l ≠ 0 := by intro h; simp [h] at hl
  let U := (Finset.univ : Finset (ZMod r)ˣ).filter (fun u : (ZMod r)ˣ => (u : ZMod r) ∈ multipliers l)
  have him : U.image (fun u : (ZMod r)ˣ => (u : ZMod r)) = multipliers l := by
    ext x
    constructor
    · intro h
      obtain ⟨u,hu,rfl⟩ := Finset.mem_image.mp h
      exact (Finset.mem_filter.mp hu).2
    · intro h
      have hnx : x ≠ 0 := by
        obtain ⟨k,hk | hk⟩ := (signed_powers l x hl).mp h
        · exact hk ▸ pow_ne_zero k hn
        · exact hk ▸ neg_ne_zero.mpr (pow_ne_zero k hn)
      exact Finset.mem_image.mpr ⟨Units.mk0 x hnx,Finset.mem_filter.mpr ⟨Finset.mem_univ _,h⟩,rfl⟩
  calc
    U.card = (U.image (fun u : (ZMod r)ˣ => (u : ZMod r))).card :=
        (Finset.card_image_of_injective _ Units.val_injective).symm
    _ = 6 := by rw [him]; exact six hr l hl

-- An injective coordinate map models the prime-order cyclic subgroup. A
-- nonidentical pair with an actual equality necessarily has unequal slopes.
theorem collision_coordinate {G : Type*} (e : ZMod r → G) (he : Function.Injective e)
    (u v a b s n : ZMod r) (different : (u,v) ≠ (s*a,s*b))
    (h : e (u+v*n) = e (s*(a+b*n))) :
    v-s*b ≠ 0 ∧ n = (s*a-u)*(v-s*b)⁻¹ := by
  have hc := he h
  have rearrange : n*(v-s*b) = s*a-u := by linear_combination hc
  have nz : v-s*b ≠ 0 := by
    intro hz
    have hconst : s*a-u=0 := by rw [←rearrange,hz,mul_zero]
    exact different (Prod.ext (sub_eq_zero.mp hconst).symm (sub_eq_zero.mp hz))
  exact ⟨nz, by rw [← div_eq_mul_inv]; exact (eq_div_iff nz).2 rearrange⟩

end OrbitSix

namespace OrbitCounting

variable {K : Type*} [Field K]

/-- Coefficients are ordered as constant term, then linear term. -/
def evaluate (p : K × K) (n : K) : K := p.1 + p.2 * n

def scale (s : K) (p : K × K) : K × K := (s * p.1, s * p.2)

theorem evaluate_scale (s : K) (p : K × K) (n : K) :
    evaluate (scale s p) n = s * evaluate p n := by
  simp [scale, evaluate, mul_add, mul_assoc]

private theorem unique_agreement {p q : K × K} (hpq : p ≠ q) {x y : K}
    (hx : evaluate p x = evaluate q x) (hy : evaluate p y = evaluate q y) : x = y := by
  by_contra hxy
  unfold evaluate at hx hy
  have hz : (p.2 - q.2) * (x - y) = 0 := by linear_combination hx - hy
  have hlin := sub_eq_zero.mp ((mul_eq_zero.mp hz).resolve_right (sub_ne_zero.mpr hxy))
  rw [hlin] at hx
  exact hpq (Prod.ext (add_right_cancel hx) hlin)

variable [Fintype K]

noncomputable def hits (p q : K × K) : Finset K := by
  classical
  exact Finset.univ.filter (fun x => p ≠ q ∧ evaluate p x = evaluate q x)

private theorem hits_card (p q : K × K) : (hits p q).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  exact unique_agreement (Finset.mem_filter.mp hx).2.1 (Finset.mem_filter.mp hx).2.2
    (Finset.mem_filter.mp hy).2.2

def strictPairs (T : ℕ) : Finset (Fin T × Fin T) :=
  ((Finset.univ : Finset (Fin T)).product Finset.univ).filter (fun ij => ij.1 < ij.2)

noncomputable def exceptional {T : ℕ} (H : Finset K) (forms : Fin T → K × K) : Finset K := by
  classical
  exact ((strictPairs T).product H).biUnion
    (fun z => hits (forms z.1.1) (scale z.2 (forms z.1.2)))

theorem mem_exceptional {T : ℕ} {H : Finset K} {forms : Fin T → K × K} {n : K} :
    n ∈ exceptional H forms ↔
      ∃ i j : Fin T, i < j ∧ ∃ s ∈ H,
        forms i ≠ scale s (forms j) ∧ evaluate (forms i) n = s * evaluate (forms j) n := by
  classical
  constructor
  · intro hn
    obtain ⟨⟨⟨i,j⟩,s⟩, hind, heq⟩ := Finset.mem_biUnion.mp hn
    have hprod := Finset.mem_product.mp hind
    have hpair := (Finset.mem_filter.mp hprod.1).2
    have h := (Finset.mem_filter.mp heq).2
    exact ⟨i,j,hpair,s,hprod.2,h.1,h.2.trans (evaluate_scale _ _ _)⟩
  · rintro ⟨i,j,hij,s,hs,hneq,hval⟩
    apply Finset.mem_biUnion.mpr
    refine ⟨((i,j),s), Finset.mem_product.mpr ⟨?_, hs⟩, ?_⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_product.mpr ⟨Finset.mem_univ _, Finset.mem_univ _⟩, hij⟩
    · exact Finset.mem_filter.mpr ⟨Finset.mem_univ _, hneq, hval.trans (evaluate_scale _ _ _).symm⟩

theorem exceptional_card_le {T : ℕ} (H : Finset K) (forms : Fin T → K × K) :
    (exceptional H forms).card ≤ H.card * T.choose 2 := by
  classical
  let indices := (strictPairs T).product H
  let test := fun z : (Fin T × Fin T) × K => hits (forms z.1.1) (scale z.2 (forms z.1.2))
  have hbound : (indices.biUnion test).card ≤ indices.card := by
    simpa only [Nat.mul_one] using
      (Finset.card_biUnion_le_card_mul indices test 1 (fun _ _ => hits_card _ _))
  have hpairs : (strictPairs T).card = T.choose 2 := by
    simpa [strictPairs] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin T))))
  calc
    (exceptional H forms).card ≤ indices.card := hbound
    _ = H.card * T.choose 2 := by
      change ((strictPairs T).product H).card = H.card * T.choose 2
      have hprod : ((strictPairs T).product H).card = (strictPairs T).card * H.card :=
        Finset.card_product (strictPairs T) H
      rw [hprod, hpairs, Nat.mul_comm]

theorem six_multiplier_bound {T : ℕ} (H : Finset K) (hH : H.card = 6)
    (forms : Fin T → K × K) : (exceptional H forms).card ≤ 6 * T.choose 2 := by
  simpa only [hH] using exceptional_card_le H forms

end OrbitCounting

namespace OrbitSix
theorem prime_orbit_bound {r T : ℕ} [Fact r.Prime] (hr : 3 < r) (l : ZMod r)
    (hl : l^2+l+1=0) (forms : Fin T → ZMod r × ZMod r) :
    (OrbitCounting.exceptional (multipliers l) forms).card ≤ 6 * T.choose 2 :=
  OrbitCounting.six_multiplier_bound _ (six hr l hl) forms
end OrbitSix
