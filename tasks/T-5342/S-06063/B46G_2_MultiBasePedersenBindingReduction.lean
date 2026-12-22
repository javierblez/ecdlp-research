import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B46G_2

open Finset

def pedCommit {ι G : Type*} [AddCommGroup G] (S : Finset ι) (H : ι → G) (G0 : G)
    (v : ι → ℤ) (r : ℤ) : G :=
  (∑ i ∈ S, (v i) • H i) + r • G0

private theorem zsmul_sum_right {ι G : Type*} [AddCommGroup G] (S : Finset ι) (c : ℤ) (f : ι → G) :
    c • (∑ i ∈ S, f i) = ∑ i ∈ S, c • (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zsmul_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, zsmul_add, ih]

/-- Multi-Base Pedersen Vector Commitment Homomorphism, Collision-to-Relation Binding Reduction &
    2-Generator Discrete-Logarithm Extraction Theorem over ANY `Finset S` and `AddCommGroup G`. -/
theorem multibase_pedersen_binding_and_dl_extraction
    {ι G : Type*} [AddCommGroup G] (S : Finset ι) (H : ι → G) (G0 : G) :
    (∀ (v1 v2 : ι → ℤ) (r1 r2 : ℤ),
      pedCommit S H G0 (fun i => v1 i + v2 i) (r1 + r2) =
        pedCommit S H G0 v1 r1 + pedCommit S H G0 v2 r2) ∧
    (∀ (v : ι → ℤ) (r c : ℤ),
      pedCommit S H G0 (fun i => c * v i) (c * r) = c • pedCommit S H G0 v r) ∧
    (∀ (v1 v2 : ι → ℤ) (r1 r2 : ℤ),
      pedCommit S H G0 v1 r1 = pedCommit S H G0 v2 r2 →
      pedCommit S H G0 (fun i => v1 i - v2 i) (r1 - r2) = 0) ∧
    (∀ (H0 : G) (v1 r1 v2 r2 : ℤ),
      v1 • H0 + r1 • G0 = v2 • H0 + r2 • G0 → (v1 - v2) • H0 = (r2 - r1) • G0) := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro v1 v2 r1 r2
    unfold pedCommit
    have hs : ∑ i ∈ S, (v1 i + v2 i) • H i = (∑ i ∈ S, (v1 i) • H i) + (∑ i ∈ S, (v2 i) • H i) := by
      rw [← sum_add_distrib]
      refine sum_congr rfl fun i _ => add_zsmul _ _ _
    rw [hs, add_zsmul]; abel
  · intro v r c
    unfold pedCommit
    rw [zsmul_add, zsmul_sum_right, ← mul_zsmul]
    congr 1
    refine sum_congr rfl fun i _ => mul_zsmul _ _ _
  · intro v1 v2 r1 r2 hcol
    unfold pedCommit at hcol ⊢
    have hs : ∑ i ∈ S, (v1 i - v2 i) • H i = (∑ i ∈ S, (v1 i) • H i) - (∑ i ∈ S, (v2 i) • H i) := by
      rw [sub_eq_add_neg, ← sum_neg_distrib, ← sum_add_distrib]
      refine sum_congr rfl fun i _ => by rw [sub_zsmul]
    rw [hs, sub_zsmul]
    calc (∑ i ∈ S, v1 i • H i) - (∑ i ∈ S, v2 i • H i) + (r1 • G0 + -(r2 • G0))
        = ((∑ i ∈ S, v1 i • H i) + r1 • G0) - ((∑ i ∈ S, v2 i • H i) + r2 • G0) := by abel
      _ = 0 := sub_eq_zero.mpr hcol
  · intro H0 v1 r1 v2 r2 hcol
    rw [sub_zsmul, sub_zsmul]
    calc v1 • H0 + -(v2 • H0)
        = (v1 • H0 + r1 • G0) - (v2 • H0 + r2 • G0) + (r2 • G0 + -(r1 • G0)) := by abel
      _ = 0 + (r2 • G0 + -(r1 • G0)) := by rw [sub_eq_zero.mpr hcol]
      _ = r2 • G0 + -(r1 • G0) := zero_add _

end B46G_2
