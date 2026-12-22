import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B42H_2

open Finset

def iterFrob {G2 : Type*} [AddCommGroup G2] (π : G2 →+ G2) : ℕ → G2 → G2
  | 0, Q => Q
  | n + 1, Q => π (iterFrob π n Q)

def frobTrace {G2 : Type*} [AddCommGroup G2] (π : G2 →+ G2) (k : ℕ) (Q : G2) : G2 :=
  ∑ j ∈ range k, iterFrob π j Q

/-- Universal `j = 0` `G_1`/`G_2` Pairing Frobenius-Antitrace Orthogonality & Cyclotomic
    Unitarity Theorem over ANY `AddCommGroups G1, G2`, `CommGroup GT`, and bilinear pairing `e`. -/
theorem j0_pairing_frobenius_antitrace_orthogonality
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (π : G2 →+ G2) (p : ℕ)
    (he_add2 : ∀ P A B, e P (A + B) = e P A * e P B)
    (he_frob : ∀ P Q, e P (π Q) = (e P Q) ^ p) :
    (∀ P Q (j : ℕ), e P (iterFrob π j Q) = (e P Q) ^ (p ^ j)) ∧
    (∀ P Q (k : ℕ),
      e P (frobTrace π k Q) = ∏ j ∈ range k, (e P Q) ^ (p ^ j) ∧
      (frobTrace π k Q = 0 → ∏ j ∈ range k, (e P Q) ^ (p ^ j) = 1)) ∧
    (∀ P Q (n : ℕ), iterFrob π n Q = -Q → (e P Q) ^ (p ^ n + 1) = 1) := by
  have he0 : ∀ P, e P 0 = 1 := fun P => by
    have h := he_add2 P 0 0
    rw [add_zero] at h
    have h1 : e P 0 * 1 = e P 0 * e P 0 := by rw [mul_one]; exact h
    exact (mul_left_cancel h1).symm
  have he_neg : ∀ P Q, e P (-Q) = (e P Q)⁻¹ := fun P Q => by
    have h : e P (-Q) * e P Q = 1 := by rw [← he_add2, neg_add_cancel, he0]
    exact eq_inv_of_mul_eq_one_left h
  have hiter : ∀ P Q (j : ℕ), e P (iterFrob π j Q) = (e P Q) ^ (p ^ j) := by
    intro P Q j
    induction j with
    | zero => simp [iterFrob]
    | succ j ih =>
      unfold iterFrob
      rw [he_frob, ih, ← pow_mul, pow_succ]
  have htr : ∀ P Q (k : ℕ), e P (frobTrace π k Q) = ∏ j ∈ range k, (e P Q) ^ (p ^ j) := by
    intro P Q k
    unfold frobTrace
    induction k with
    | zero => simp [he0]
    | succ k ih =>
      rw [sum_range_succ, prod_range_succ, he_add2, ih, hiter]
  refine ⟨hiter, ?_, ?_⟩
  · intro P Q k
    refine ⟨htr P Q k, fun hz => ?_⟩
    rw [← htr P Q k, hz, he0]
  · intro P Q n hanti
    have h1 := hiter P Q n
    rw [hanti, he_neg] at h1
    rw [pow_add, pow_one, ← h1, inv_mul_cancel]

end B42H_2
