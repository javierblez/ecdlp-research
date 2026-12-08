import Mathlib.Algebra.Field.ZMod
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Finset.Prod
import Mathlib.Data.Nat.Choose.Cast
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic.LinearCombination

namespace ShoupBound

/-- Evaluate an affine form with its constant and linear coefficients. -/
def affineEval {K : Type*} [Field K] (L : K × K) (x : K) : K :=
  L.1 + L.2 * x

/-- Distinct affine forms over a field agree at at most one element. -/
theorem affine_agreement_unique {K : Type*} [Field K] {L M : K × K}
    (h : L ≠ M) {x y : K} (hx : affineEval L x = affineEval M x)
    (hy : affineEval L y = affineEval M y) : x = y := by
  by_contra hxy
  unfold affineEval at hx hy
  have hprod : (L.2 - M.2) * (x - y) = 0 := by
    linear_combination hx - hy
  have hcoef : L.2 = M.2 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hprod).resolve_right (sub_ne_zero.mpr hxy))
  apply h
  apply Prod.ext
  · rw [hcoef] at hx
    exact add_right_cancel hx
  · exact hcoef

/-- Exceptional points for a fixed family of affine forms; repeated forms are ignored. -/
noncomputable def exceptional {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (forms : Fin q → K × K) : Finset K := by
  classical
  exact Finset.univ.filter fun x =>
    ∃ i j, i < j ∧ forms i ≠ forms j ∧ affineEval (forms i) x = affineEval (forms j) x

/-- The exceptional set is a union of at most one point per unordered pair of indices. -/
theorem exceptional_card_le {K : Type*} [Field K] [Fintype K] {q : ℕ}
    (forms : Fin q → K × K) : (exceptional forms).card ≤ q.choose 2 := by
  classical
  let indices : Finset (Fin q) := Finset.univ
  let pairs := (indices.product indices).filter fun pair => pair.1 < pair.2
  let roots (pair : Fin q × Fin q) := (Finset.univ : Finset K).filter fun x =>
    forms pair.1 ≠ forms pair.2 ∧
    affineEval (forms pair.1) x = affineEval (forms pair.2) x
  have subset_union : exceptional forms ⊆ pairs.biUnion roots := by
    intro x hx
    obtain ⟨i, j, hij, hne, hval⟩ := (Finset.mem_filter.mp hx).2
    refine Finset.mem_biUnion.mpr ⟨(i, j), ?_, ?_⟩
    · simp [pairs, indices, hij]
    · simp [roots, hne, hval]
  have roots_card (pair : Fin q × Fin q) : (roots pair).card ≤ 1 := by
    refine Finset.card_le_one.mpr ?_
    intro x hx y hy
    exact affine_agreement_unique (Finset.mem_filter.mp hx).2.1
      (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2
  have pairs_card : pairs.card = q.choose 2 := by
    simpa [pairs, indices] using (Finset.card_product_filter_lt (s := indices))
  calc
    (exceptional forms).card ≤ (pairs.biUnion roots).card := Finset.card_le_card subset_union
    _ ≤ pairs.card * 1 := Finset.card_biUnion_le_card_mul pairs roots 1 (fun _ _ => roots_card _)
    _ = q.choose 2 := by simpa using pairs_card

/-- The fixed-family collision bound over the prime field used in Shoup's argument. -/
theorem primeField_exceptional_card_le {r q : ℕ} [Fact r.Prime]
    (forms : Fin q → ZMod r × ZMod r) :
    (exceptional forms).card ≤ q * (q - 1) / 2 := by
  simpa only [Nat.choose_two_right] using (exceptional_card_le forms)

/-- Under the uniform law on ZMod r, a set has probability equal to its size divided by r. -/
theorem uniform_collision_probability_le {r q : ℕ} [Fact r.Prime]
    (forms : Fin q → ZMod r × ZMod r) :
    ((exceptional forms).card : ℚ) / (r : ℚ) ≤
      (q : ℚ) * ((q : ℚ) - 1) / (2 * (r : ℚ)) := by
  have hcard : ((exceptional forms).card : ℚ) ≤ (q.choose 2 : ℚ) :=
    Nat.cast_le.mpr (exceptional_card_le forms)
  calc
    ((exceptional forms).card : ℚ) / (r : ℚ) ≤ (q.choose 2 : ℚ) / (r : ℚ) :=
      div_le_div_of_nonneg_right hcard (Nat.cast_nonneg r)
    _ = _ := by rw [Nat.cast_choose_two, div_div]

end ShoupBound


namespace ScaledAffineBound

variable {K : Type*} [Field K] [Fintype K]

/-- Scaling the two coefficients of an affine form. -/
def scale (c : K) (f : K × K) : K × K := (c * f.1, c * f.2)

/-- A nontrivial equality of forms evaluated at an input. -/
noncomputable def hits (f g : K × K) : Finset K := by
  classical
  exact Finset.univ.filter fun x => f ≠ g ∧ ShoupBound.affineEval f x = ShoupBound.affineEval g x

theorem hits_card_le_one (f g : K × K) : (hits f g).card ≤ 1 := by
  classical
  refine Finset.card_le_one.mpr ?_
  intro x hx y hy
  exact ShoupBound.affine_agreement_unique (Finset.mem_filter.mp hx).2.1
    (Finset.mem_filter.mp hx).2.2 (Finset.mem_filter.mp hy).2.2

def pairs (q : ℕ) : Finset (Fin q × Fin q) :=
  ((Finset.univ : Finset (Fin q)).product Finset.univ).filter fun ij => ij.1 < ij.2

/-- Inter-query orbit equalities and nontrivial appearances of the zero value. -/
noncomputable def exceptional {q : ℕ} (C : Finset K) (forms : Fin q → K × K) : Finset K := by
  classical
  exact ((pairs q).product C).biUnion
      (fun z => hits (forms z.1.1) (scale z.2 (forms z.1.2))) ∪
    (Finset.univ : Finset (Fin q)).biUnion (fun i => hits (forms i) (0,0))

theorem exceptional_card_le {q : ℕ} (C : Finset K) (forms : Fin q → K × K) :
    (exceptional C forms).card ≤ C.card * q.choose 2 + q := by
  classical
  let indices := (pairs q).product C
  let pairHits (z : (Fin q × Fin q) × K) := hits (forms z.1.1) (scale z.2 (forms z.1.2))
  let zeroHits (i : Fin q) := hits (forms i) (0,0)
  have pairBound : (indices.biUnion pairHits).card ≤ indices.card := by
    simpa only [Nat.mul_one] using
      (Finset.card_biUnion_le_card_mul indices pairHits 1 (fun _ _ => hits_card_le_one _ _))
  have zeroBound : ((Finset.univ : Finset (Fin q)).biUnion zeroHits).card ≤ q := by
    simpa only [Nat.mul_one, Finset.card_univ, Fintype.card_fin] using
      (Finset.card_biUnion_le_card_mul (Finset.univ : Finset (Fin q)) zeroHits 1
        (fun _ _ => hits_card_le_one _ _))
  have pairCard : (pairs q).card = q.choose 2 := by
    simpa [pairs] using (Finset.card_product_filter_lt (s := (Finset.univ : Finset (Fin q))))
  have indexCard : indices.card = C.card * q.choose 2 := by
    change ((pairs q).product C).card = C.card * q.choose 2
    have hprod : ((pairs q).product C).card = (pairs q).card * C.card :=
      Finset.card_product (pairs q) C
    rw [hprod, pairCard, Nat.mul_comm]
  calc
    (exceptional C forms).card ≤ (indices.biUnion pairHits).card +
        ((Finset.univ : Finset (Fin q)).biUnion zeroHits).card := Finset.card_union_le _ _
    _ ≤ _ := Nat.add_le_add (pairBound.trans_eq indexCard) zeroBound

/-- Six allowed scalars give a constant-factor change to the finite-family collision bound. -/
theorem six_scalar_bound {r q : ℕ} [Fact r.Prime] (C : Finset (ZMod r))
    (hC : C.card ≤ 6) (forms : Fin q → ZMod r × ZMod r) :
    (exceptional C forms).card ≤ 6 * q.choose 2 + q :=
  (exceptional_card_le C forms).trans (Nat.add_le_add_right (Nat.mul_le_mul_right _ hC) _)

end ScaledAffineBound
