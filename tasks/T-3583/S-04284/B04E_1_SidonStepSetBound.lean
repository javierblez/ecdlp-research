import Mathlib.Data.Finset.Card
import Mathlib.Data.Finset.Prod
import Mathlib.Tactic.Linarith

namespace B04E_1

open Finset

/-- Exact Sidon / Golomb-ruler distinct-difference bound: if pairwise differences `a - b`
    for distinct `a, b ∈ S` are injective on `S.offDiag` and land in a target set `T`,
    then `|S| * (|S| - 1) ≤ |T|`. -/
theorem sidon_offdiag_card_bound {G : Type*} [Sub G] [DecidableEq G]
    (S T : Finset G)
    (hmaps : ∀ p ∈ S.offDiag, p.1 - p.2 ∈ T)
    (hinj : ∀ p ∈ S.offDiag, ∀ q ∈ S.offDiag, p.1 - p.2 = q.1 - q.2 → p = q) :
    S.card * (S.card - 1) ≤ T.card := by
  have hle : S.offDiag.card ≤ T.card :=
    Finset.card_le_card_of_injOn (fun p => p.1 - p.2) hmaps hinj
  rw [Finset.offDiag_card] at hle
  have hmul : S.card * (S.card - 1) = S.card * S.card - S.card := by
    cases h : S.card with
    | zero => simp
    | succ n =>
      simp only [Nat.add_sub_cancel]
      have : (n + 1) * n = (n + 1) * (n + 1) - (n + 1) := by
        rw [Nat.mul_add, Nat.mul_one, Nat.add_sub_cancel]
      exact this
  rw [hmul]
  exact hle

/-- Quadratic Sidon/Golomb-ruler ceiling: `s * (s - 1) ≤ M → (2*s - 1)^2 ≤ 4*M + 1`. -/
theorem sidon_quadratic_ceiling (s M : ℤ) (h : s * (s - 1) ≤ M) :
    (2 * s - 1) ^ 2 ≤ 4 * M + 1 := by
  nlinarith

end B04E_1
