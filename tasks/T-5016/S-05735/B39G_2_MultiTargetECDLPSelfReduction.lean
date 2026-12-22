import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B39G_2

open Finset

private lemma sum_zsmul_eq {ι G : Type*} [AddCommGroup G] (s : Finset ι) (c : ι → ℤ) (P : G) :
    (∑ i ∈ s, c i • P) = (∑ i ∈ s, c i) • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, ih, add_zsmul]

/-- Multi-Target ECDLP Random Self-Reduction, Arbitrary-`Finset` Batch Linear Compression &
    Cross-Target Pollard-Rho Collision Extraction Theorem over ANY `AddCommGroup G`. -/
theorem multi_target_ecdlp_self_reduction_and_collision {ι G : Type*} [AddCommGroup G]
    (G0 : G) (r : ℤ) (hord : ∀ k : ℤ, k • G0 = 0 ↔ r ∣ k) :
    (∀ (x α β y αInv : ℤ),
      α • (x • G0) + β • G0 = y • G0 →
      r ∣ (αInv * α - 1) →
      let xHat := αInv * (y - β)
      x • G0 = xHat • G0 ∧ r ∣ (x - xHat)) ∧
    (∀ (s : Finset ι) (x c : ι → ℤ),
      (∑ i ∈ s, c i • (x i • G0)) = (∑ i ∈ s, c i * x i) • G0) ∧
    (∀ (a1 b1 a2 b2 x1 x2 : ℤ),
      a1 • G0 + b1 • (x1 • G0) = a2 • G0 + b2 • (x2 • G0) →
      r ∣ (b1 * x1 - b2 * x2 - (a2 - a1))) ∧
    (∀ (a1 a2 b bInv x1 x2 : ℤ),
      a1 • G0 + b • (x1 • G0) = a2 • G0 + b • (x2 • G0) →
      r ∣ (bInv * b - 1) →
      r ∣ ((x1 - x2) - bInv * (a2 - a1))) := by
  have hrG : r • G0 = 0 := (hord r).mpr (dvd_refl r)
  have hkill : ∀ (m : ℤ), r ∣ (m - 1) → m • G0 = G0 := fun m ⟨u, hu⟩ => by
    have hm : m = 1 + u * r := by
      calc m = (m - 1) + 1 := by ring
        _ = r * u + 1 := by rw [hu]
        _ = 1 + u * r := by ring
    rw [hm, add_zsmul, one_zsmul, mul_zsmul, hrG, zsmul_zero, add_zero]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x α β y αInv hq hinv
    dsimp only
    have hαx : (α * x) • G0 = (y - β) • G0 := by
      rw [sub_zsmul, ← hq, ← mul_zsmul]; abel
    have hx : x • G0 = (αInv * (y - β)) • G0 := by
      calc x • G0 = x • ((αInv * α) • G0) := by rw [hkill _ hinv]
        _ = αInv • ((α * x) • G0) := by rw [← mul_zsmul, ← mul_zsmul, show x * (αInv * α) = αInv * (α * x) by ring]
        _ = αInv • ((y - β) • G0) := by rw [hαx]
        _ = (αInv * (y - β)) • G0 := (mul_zsmul G0 αInv (y - β)).symm
    refine ⟨hx, ?_⟩
    apply (hord _).mp
    rw [sub_zsmul, hx]; abel
  · intro s x c
    rw [← sum_zsmul_eq]
    apply sum_congr rfl
    intro i _
    rw [mul_zsmul]
  · intro a1 b1 a2 b2 x1 x2 hcol
    apply (hord _).mp
    have h0 : (a1 + b1 * x1 - (a2 + b2 * x2)) • G0 = 0 := by
      rw [sub_zsmul, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, hcol]; abel
    have heq : b1 * x1 - b2 * x2 - (a2 - a1) = a1 + b1 * x1 - (a2 + b2 * x2) := by ring
    rw [heq]; exact h0
  · intro a1 a2 b bInv x1 x2 hcol hinv
    have hbd : r ∣ (b * (x1 - x2) - (a2 - a1)) := by
      have h0 : (b * (x1 - x2) - (a2 - a1)) • G0 = 0 := by
        have h1 : (a1 + b * x1 - (a2 + b * x2)) • G0 = 0 := by
          rw [sub_zsmul, add_zsmul, add_zsmul, mul_zsmul, mul_zsmul, hcol]; abel
        have heq : b * (x1 - x2) - (a2 - a1) = a1 + b * x1 - (a2 + b * x2) := by ring
        rw [heq]; exact h1
      exact (hord _).mp h0
    rcases hinv with ⟨u, hu⟩
    rcases hbd with ⟨v, hv⟩
    refine ⟨bInv * v - u * (x1 - x2), ?_⟩
    calc (x1 - x2) - bInv * (a2 - a1)
        = bInv * (b * (x1 - x2) - (a2 - a1)) - (bInv * b - 1) * (x1 - x2) := by ring
      _ = bInv * (r * v) - (r * u) * (x1 - x2) := by rw [hv, hu]
      _ = r * (bInv * v - u * (x1 - x2)) := by ring

end B39G_2
