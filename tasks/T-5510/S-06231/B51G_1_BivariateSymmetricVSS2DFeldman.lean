import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

namespace B51G_1

open Finset

private theorem my_sum_comm {α β M : Type*} [AddCommMonoid M] (s : Finset α) (t : Finset β)
    (f : α → β → M) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s' ha ih =>
    rw [sum_insert ha, ih, ← sum_add_distrib]
    exact sum_congr rfl fun j _ => (sum_insert (f := fun i => f i j) ha).symm

private theorem sum_zsmul_left {ι G : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

def bivEval {t : ℕ} (a : Fin t → Fin t → ℤ) (x y : ℤ) : ℤ :=
  ∑ i : Fin t, ∑ j : Fin t, a i j * x ^ i.val * y ^ j.val

/-- BGW / Pedersen Bivariate Symmetric Polynomial Verifiable Secret Sharing (`VSS`):
    Exact Pairwise Share Symmetry, Origin Secret Recovery & 2D Feldman Commitment Verification. -/
theorem bivariate_symmetric_vss_2d_feldman
    {G : Type*} [AddCommGroup G] (t : ℕ) (ht : 0 < t)
    (G0 : G) (a : Fin t → Fin t → ℤ) (hsym : ∀ i j : Fin t, a i j = a j i) :
    let C : Fin t → Fin t → G := fun i j => (a i j) • G0
    (∀ x y : ℤ, bivEval a x y = bivEval a y x) ∧
    (bivEval a 0 0 = a ⟨0, ht⟩ ⟨0, ht⟩) ∧
    (∀ x y : ℤ, (bivEval a x y) • G0 = ∑ i : Fin t, ∑ j : Fin t, (x ^ i.val * y ^ j.val) • C i j) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro x y
    unfold bivEval
    rw [my_sum_comm]
    refine sum_congr rfl fun j _ => sum_congr rfl fun i _ => ?_
    rw [hsym i j]; ring
  · unfold bivEval
    rw [sum_eq_single (⟨0, ht⟩ : Fin t)]
    · rw [sum_eq_single (⟨0, ht⟩ : Fin t)]
      · simp
      · intro j _ hj
        have hpos : j.val ≠ 0 := fun h0 => hj (Fin.ext h0)
        rw [zero_pow hpos, mul_zero]
      · intro h; exact absurd (mem_univ _) h
    · intro i _ hi
      apply sum_eq_zero
      intro j _
      have hpos : i.val ≠ 0 := fun h0 => hi (Fin.ext h0)
      rw [zero_pow hpos, mul_zero, zero_mul]
    · intro h; exact absurd (mem_univ _) h
  · intro x y
    unfold bivEval
    rw [sum_zsmul_left]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_zsmul_left]
    refine sum_congr rfl fun j _ => ?_
    rw [show a i j * x ^ i.val * y ^ j.val = (x ^ i.val * y ^ j.val) * a i j by ring, mul_zsmul]

end B51G_1
