import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring

namespace B125G_2

private lemma sum_range_two_mul {F : Type*} [AddCommMonoid F] (g : ℕ → F) (N : ℕ) :
    (∑ j ∈ Finset.range (2 * N), g j) =
    (∑ i ∈ Finset.range N, g i) + (∑ i ∈ Finset.range N, g (i + N)) := by
  have hsplit : ∀ a b : ℕ,
      (∑ j ∈ Finset.range (a + b), g j) =
      (∑ i ∈ Finset.range a, g i) + (∑ i ∈ Finset.range b, g (a + i)) := by
    intro a b
    induction b with
    | zero => simp
    | succ k ih =>
      rw [← Nat.add_assoc, Finset.sum_range_succ, Finset.sum_range_succ, ih, add_assoc]
  have h2 : 2 * N = N + N := by ring
  rw [h2, hsplit N N]
  congr 1
  refine Finset.sum_congr rfl fun i _ => by rw [Nat.add_comm]

/-- `BaseFold` (Zeilberger-Chen-Fisch, CRYPTO 2024) Foldable Linear-Code Multilinear PCS:
    Diagonal-Twist Codeword Fold-Commutation & Sumcheck-Coupled Multilinear Folding Theorem. -/
theorem basefold_foldable_code_multilinear_pcs {F : Type*} [CommRing F] :
    (∀ (S : Finset ℕ) (cL cR t w : ℕ → F) (α : F),
      let encL := fun j => cL j + t j * cR j
      let encR := fun j => cL j - t j * cR j
      (∀ j, t j * (encL j + encR j) + α * (encL j - encR j) = 2 * t j * (cL j + α * cR j)) ∧
      (∑ j ∈ S, w j * (t j * (encL j + encR j) + α * (encL j - encR j))) =
        2 * ∑ j ∈ S, w j * t j * (cL j + α * cR j)) ∧
    (∀ (N : ℕ) (f eq : ℕ → F) (α : F),
      let h := fun X => ∑ i ∈ Finset.range N, ((1 - X) * f i + X * f (i + N)) * ((1 - X) * eq i + X * eq (i + N))
      let f' := fun i => (1 - α) * f i + α * f (i + N)
      let eq' := fun i => (1 - α) * eq i + α * eq (i + N)
      h 0 + h 1 = (∑ j ∈ Finset.range (2 * N), f j * eq j) ∧
      (∑ i ∈ Finset.range N, f' i * eq' i) = h α ∧
      h α = (1 - α) ^ 2 * h 0 + α ^ 2 * h 1 +
        α * (1 - α) * ∑ i ∈ Finset.range N, (f i * eq (i + N) + f (i + N) * eq i)) := by
  refine ⟨?_, ?_⟩
  · intro S cL cR t w α encL encR
    have hpt : ∀ j, t j * (encL j + encR j) + α * (encL j - encR j) = 2 * t j * (cL j + α * cR j) := by
      intro j; dsimp only [encL, encR]; ring
    refine ⟨hpt, ?_⟩
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    rw [hpt j]; ring
  · intro N f eq α h f' eq'
    have h0 : h 0 = ∑ i ∈ Finset.range N, f i * eq i := by
      dsimp only [h]
      refine Finset.sum_congr rfl fun i _ => by ring
    have h1 : h 1 = ∑ i ∈ Finset.range N, f (i + N) * eq (i + N) := by
      dsimp only [h]
      refine Finset.sum_congr rfl fun i _ => by ring
    refine ⟨?_, rfl, ?_⟩
    · rw [h0, h1, sum_range_two_mul (fun j => f j * eq j) N]
    · rw [h0, h1]
      dsimp only [h]
      rw [Finset.mul_sum, Finset.mul_sum, Finset.mul_sum,
        ← Finset.sum_add_distrib, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun i _ => by ring

end B125G_2
