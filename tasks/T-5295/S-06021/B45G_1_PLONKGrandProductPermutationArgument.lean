import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Data.Fintype.Basic
import Mathlib.Logic.Equiv.Defs
import Mathlib.Tactic.Ring

namespace B45G_1

open Finset

/-- PLONK (Gabizon-Williamson-Ciobotaru 2019) Copy-Constraint Grand-Product Completeness &
    Accumulator Recurrence Telescoping (`Z_N = 1`) Theorem over ANY `Field F`. -/
theorem plonk_grand_product_permutation_argument {F : Type*} [Field F] :
    (∀ {α : Type*} [Fintype α] (σ : Equiv.Perm α) (f tag : α → F) (β γ : F),
      (∀ i : α, f (σ i) = f i) →
      (∏ i : α, (f i + β * tag i + γ)) = ∏ i : α, (f i + β * tag (σ i) + γ)) ∧
    (∀ (N : ℕ) (Z num den : ℕ → F),
      Z 0 = 1 →
      (∀ k : ℕ, k < N → Z (k + 1) * den k = Z k * num k) →
      Z N * (∏ k ∈ range N, den k) = ∏ k ∈ range N, num k ∧
      ((∏ k ∈ range N, num k) = (∏ k ∈ range N, den k) → (∏ k ∈ range N, den k) ≠ 0 → Z N = 1)) := by
  constructor
  · intro α _ σ f tag β γ hcopy
    calc ∏ i : α, (f i + β * tag i + γ)
        = ∏ i : α, (f (σ i) + β * tag (σ i) + γ) := (Equiv.prod_comp σ (fun i => f i + β * tag i + γ)).symm
      _ = ∏ i : α, (f i + β * tag (σ i) + γ) := by
          refine prod_congr rfl fun i _ => by rw [hcopy i]
  · intro N Z num den hZ0 hstep
    have htel : ∀ m : ℕ, m ≤ N → Z m * (∏ k ∈ range m, den k) = ∏ k ∈ range m, num k := by
      intro m
      induction m with
      | zero => intro _; simp [hZ0]
      | succ m ih =>
        intro hm
        have hprev := ih (Nat.le_of_succ_le hm)
        have hlt : m < N := hm
        rw [prod_range_succ, prod_range_succ]
        calc Z (m + 1) * ((∏ k ∈ range m, den k) * den m)
            = (Z (m + 1) * den m) * (∏ k ∈ range m, den k) := by ring
          _ = (Z m * num m) * (∏ k ∈ range m, den k) := by rw [hstep m hlt]
          _ = (Z m * (∏ k ∈ range m, den k)) * num m := by ring
          _ = (∏ k ∈ range m, num k) * num m := by rw [hprev]
    have hN := htel N (le_refl N)
    refine ⟨hN, ?_⟩
    intro heq hne
    rw [heq] at hN
    exact mul_right_cancel₀ hne (by simpa using hN)

end B45G_1
