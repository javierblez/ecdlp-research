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
