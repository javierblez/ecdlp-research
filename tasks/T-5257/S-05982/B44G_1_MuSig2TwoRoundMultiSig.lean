import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B44G_1

open Finset

private theorem sum_zsmul_left {ι G : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

private theorem zsmul_sum_right {ι G : Type*} [AddCommGroup G] (S : Finset ι) (c : ℤ) (f : ι → G) :
    c • (∑ i ∈ S, f i) = ∑ i ∈ S, c • (f i) := by
  classical
  induction S using Finset.induction_on with
  | empty => simp [zsmul_zero]
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, zsmul_add, ih]

/-- MuSig2 (Nick-Ruffing-Seurin, CRYPTO 2021) 2-Round EC-Schnorr Multi-Signature Completeness,
    Partial-Signature Verification & Exact Naive Rogue-Key Forgery over ANY `AddCommGroup G`. -/
theorem musig2_two_round_multisig_and_rogue_key
    {ι G : Type*} [AddCommGroup G] (S : Finset ι) (G0 : G)
    (x r1 r2 a : ι → ℤ) (b c : ℤ) :
    let X : ι → G := fun i => (x i) • G0
    let R1 : ι → G := fun i => (r1 i) • G0
    let R2 : ι → G := fun i => (r2 i) • G0
    let s : ι → ℤ := fun i => r1 i + b * r2 i + c * a i * x i
    let XAgg : G := ∑ i ∈ S, (a i) • X i
    let RAgg : G := (∑ i ∈ S, R1 i) + b • (∑ i ∈ S, R2 i)
    let sAgg : ℤ := ∑ i ∈ S, s i
    (∀ i : ι, (s i) • G0 = R1 i + b • R2 i + (c * a i) • X i) ∧
    (sAgg • G0 = RAgg + c • XAgg) ∧
    (∀ (X_honest : G) (x_adv k_adv : ℤ),
      let X_rogue := x_adv • G0 - X_honest
      (k_adv + c * x_adv) • G0 = k_adv • G0 + c • (X_honest + X_rogue)) := by
  dsimp only
  have hpart : ∀ i : ι,
      (r1 i + b * r2 i + c * a i * x i) • G0 =
      (r1 i) • G0 + b • ((r2 i) • G0) + (c * a i) • ((x i) • G0) := by
    intro i
    rw [add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]
  refine ⟨hpart, ?_, ?_⟩
  · calc (∑ i ∈ S, (r1 i + b * r2 i + c * a i * x i)) • G0
        = ∑ i ∈ S, (r1 i + b * r2 i + c * a i * x i) • G0 := sum_zsmul_left S _ G0
      _ = ∑ i ∈ S, ((r1 i) • G0 + b • ((r2 i) • G0) + c • ((a i) • ((x i) • G0))) := by
          refine sum_congr rfl fun i _ => ?_
          rw [hpart i, mul_zsmul]
      _ = (∑ i ∈ S, (r1 i) • G0) + (∑ i ∈ S, b • ((r2 i) • G0)) +
          (∑ i ∈ S, c • ((a i) • ((x i) • G0))) := by
          rw [sum_add_distrib, sum_add_distrib]
      _ = (∑ i ∈ S, (r1 i) • G0) + b • (∑ i ∈ S, (r2 i) • G0) +
          c • (∑ i ∈ S, (a i) • ((x i) • G0)) := by
          rw [zsmul_sum_right, zsmul_sum_right]
  · intro X_honest x_adv k_adv
    have hcancel : X_honest + (x_adv • G0 - X_honest) = x_adv • G0 := by abel
    rw [hcancel, add_zsmul, ← mul_zsmul]

end B44G_1
