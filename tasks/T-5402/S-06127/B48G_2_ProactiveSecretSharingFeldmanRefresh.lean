import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Data.Fintype.Fin
import Mathlib.Tactic.Ring

namespace B48G_2

open Finset

private theorem sum_zsmul_left {ι G : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

/-- Herzberg-Jarecki-Krawczyk-Yung (CRYPTO 1995) Proactive Secret Sharing (`PSS`) Zero-Share Refresh
    Invariance, Public-Key Preservation & Refreshed Feldman Commitment Verification. -/
theorem proactive_secret_sharing_feldman_refresh
    {ι G : Type*} [AddCommGroup G] (S : Finset ι) (t : ℕ) (ht : 0 < t)
    (G0 : G) (a b : Fin t → ℤ) (x lam : ι → ℤ)
    (hb0 : b ⟨0, ht⟩ = 0)
    (hrec_s : ∑ i ∈ S, lam i * (∑ k : Fin t, a k * (x i) ^ k.val) = a ⟨0, ht⟩)
    (hrec_d : ∑ i ∈ S, lam i * (∑ k : Fin t, b k * (x i) ^ k.val) = 0) :
    let s : ι → ℤ := fun i => ∑ k : Fin t, a k * (x i) ^ k.val
    let δ : ι → ℤ := fun i => ∑ k : Fin t, b k * (x i) ^ k.val
    let s' : ι → ℤ := fun i => s i + δ i
    let C : Fin t → G := fun k => (a k) • G0
    let Δ : Fin t → G := fun k => (b k) • G0
    let C' : Fin t → G := fun k => C k + Δ k
    (∑ i ∈ S, lam i * s' i = a ⟨0, ht⟩) ∧
    (C' ⟨0, ht⟩ = C ⟨0, ht⟩) ∧
    (∀ i : ι, (s' i) • G0 = ∑ k : Fin t, ((x i) ^ k.val) • C' k) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · calc ∑ i ∈ S, lam i * ((∑ k : Fin t, a k * (x i) ^ k.val) + ∑ k : Fin t, b k * (x i) ^ k.val)
        = ∑ i ∈ S, (lam i * (∑ k : Fin t, a k * (x i) ^ k.val) +
                    lam i * (∑ k : Fin t, b k * (x i) ^ k.val)) := by
          exact sum_congr rfl fun i _ => mul_add _ _ _
      _ = (∑ i ∈ S, lam i * (∑ k : Fin t, a k * (x i) ^ k.val)) +
          (∑ i ∈ S, lam i * (∑ k : Fin t, b k * (x i) ^ k.val)) := sum_add_distrib
      _ = a ⟨0, ht⟩ + 0 := by rw [hrec_s, hrec_d]
      _ = a ⟨0, ht⟩ := add_zero _
  · rw [hb0, zero_zsmul, add_zero]
  · intro i
    calc ((∑ k : Fin t, a k * (x i) ^ k.val) + ∑ k : Fin t, b k * (x i) ^ k.val) • G0
        = (∑ k : Fin t, (a k + b k) * (x i) ^ k.val) • G0 := by
          congr 1; rw [← sum_add_distrib]
          exact sum_congr rfl fun k _ => by ring
      _ = ∑ k : Fin t, ((a k + b k) * (x i) ^ k.val) • G0 := sum_zsmul_left _ _ G0
      _ = ∑ k : Fin t, ((x i) ^ k.val) • ((a k) • G0 + (b k) • G0) := by
          refine sum_congr rfl fun k _ => ?_
          rw [mul_comm, mul_zsmul, add_zsmul]

end B48G_2
