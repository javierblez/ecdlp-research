import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B38H_1

open Finset

def iterEnd {G : Type*} [AddCommGroup G] (ψ : G →+ G) : ℕ → G → G
  | 0, Q => Q
  | k + 1, Q => ψ (iterEnd ψ k Q)

private lemma iterEnd_add {G : Type*} [AddCommGroup G] (ψ : G →+ G) (a b : ℕ) (Q : G) :
    iterEnd ψ (a + b) Q = iterEnd ψ a (iterEnd ψ b Q) := by
  induction a with
  | zero => simp [iterEnd]
  | succ k ih =>
    have h1 : k + 1 + b = (k + b) + 1 := by omega
    rw [h1]; unfold iterEnd; rw [ih]

private lemma iterEnd_neg {G : Type*} [AddCommGroup G] (ψ : G →+ G) (k : ℕ) (Q : G) :
    iterEnd ψ k (-Q) = -iterEnd ψ k Q := by
  induction k with
  | zero => rfl
  | succ n ih => unfold iterEnd; rw [ih, map_neg]

private lemma iterEnd_sub {G : Type*} [AddCommGroup G] (ψ : G →+ G) (k : ℕ) (Q R : G) :
    iterEnd ψ k (Q - R) = iterEnd ψ k Q - iterEnd ψ k R := by
  induction k with
  | zero => rfl
  | succ n ih => unfold iterEnd; rw [ih, map_sub]

/-- Universal `BLS-(6*m)` (`∀ m : ℕ`) `G_2` GLS Frobenius Order-`6m` Antipodal Folding &
    `3m → 2m` Minimal Cyclotomic Basis Reduction Theorem over ANY `AddCommGroup G`. -/
theorem universal_bls6m_gls_frobenius_folding {G : Type*} [AddCommGroup G]
    (ψ : G →+ G) (m : ℕ)
    (hcyc : ∀ Q : G, iterEnd ψ (2 * m) Q - iterEnd ψ m Q + Q = 0) (P : G) :
    (∀ Q : G, iterEnd ψ (3 * m) Q = -Q ∧ iterEnd ψ (6 * m) Q = Q ∧
      ∀ k : ℕ, iterEnd ψ (k + 3 * m) Q = -iterEnd ψ k Q) ∧
    (∀ k l : ℕ → ℤ,
      ∑ i ∈ range (3 * m), (k i • iterEnd ψ i P + l i • iterEnd ψ (i + 3 * m) P) =
      ∑ i ∈ range (3 * m), (k i - l i) • iterEnd ψ i P) ∧
    (∀ a c : ℕ → ℤ,
      (∑ i ∈ range (2 * m), a i • iterEnd ψ i P) + (∑ i ∈ range m, c i • iterEnd ψ (i + 2 * m) P) =
      ∑ i ∈ range m, ((a i - c i) • iterEnd ψ i P + (a (i + m) + c i) • iterEnd ψ (i + m) P)) := by
  have h2m : ∀ Q : G, iterEnd ψ (2 * m) Q = iterEnd ψ m Q - Q := fun Q => by
    have h := congrArg (fun x => x + iterEnd ψ m Q - Q) (hcyc Q)
    calc iterEnd ψ (2 * m) Q = iterEnd ψ (2 * m) Q - iterEnd ψ m Q + Q + iterEnd ψ m Q - Q := by abel
      _ = 0 + iterEnd ψ m Q - Q := h
      _ = iterEnd ψ m Q - Q := by abel
  have h3m : ∀ Q : G, iterEnd ψ (3 * m) Q = -Q := fun Q => by
    rw [show 3 * m = m + 2 * m by omega, iterEnd_add, h2m, iterEnd_sub,
        ← iterEnd_add, show m + m = 2 * m by omega, h2m]
    abel
  have h6m : ∀ Q : G, iterEnd ψ (6 * m) Q = Q := fun Q => by
    rw [show 6 * m = 3 * m + 3 * m by omega, iterEnd_add, h3m, h3m, neg_neg]
  have hk3m : ∀ k Q, iterEnd ψ (k + 3 * m) Q = -iterEnd ψ k Q := fun k Q => by
    rw [iterEnd_add, h3m, iterEnd_neg]
  refine ⟨fun Q => ⟨h3m Q, h6m Q, fun k => hk3m k Q⟩, ?_, ?_⟩
  · intro k l
    apply sum_congr rfl
    intro i _
    rw [hk3m i P, zsmul_neg, sub_zsmul]
  · intro a c
    have hsplit : ∑ i ∈ range (2 * m), a i • iterEnd ψ i P =
        (∑ i ∈ range m, a i • iterEnd ψ i P) + (∑ i ∈ range m, a (i + m) • iterEnd ψ (i + m) P) := by
      rw [show 2 * m = m + m by omega, sum_range_add]
      congr 1
      apply sum_congr rfl
      intro i _
      rw [Nat.add_comm m i]
    rw [hsplit, add_assoc, ← sum_add_distrib, ← sum_add_distrib]
    apply sum_congr rfl
    intro i _
    rw [iterEnd_add ψ i (2 * m), h2m P, iterEnd_sub, ← iterEnd_add, zsmul_sub, sub_zsmul, add_zsmul]
    abel

end B38H_1
