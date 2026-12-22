import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B46E_2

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

/-- FROST (Komlo-Goldberg, SAC 2020) `t`-of-`n` Threshold Schnorr Signature Completeness,
    Aggregate Single-Key Verification & Exact Misbehavior Accountability over ANY `AddCommGroup G`. -/
theorem frost_threshold_schnorr_and_accountability
    {ι G : Type*} [AddCommGroup G] (S : Finset ι) (G0 : G)
    (sk c : ℤ) (s lam d e ρ : ι → ℤ)
    (hsec : ∑ i ∈ S, lam i * s i = sk) :
    let PK : G := sk • G0
    let Y : ι → G := fun i => (s i) • G0
    let D : ι → G := fun i => (d i) • G0
    let E : ι → G := fun i => (e i) • G0
    let R : G := ∑ i ∈ S, (D i + (ρ i) • E i)
    let z : ι → ℤ := fun i => d i + ρ i * e i + c * lam i * s i
    (∀ i : ι, (z i) • G0 = D i + (ρ i) • E i + (c * lam i) • Y i) ∧
    ((∑ i ∈ S, z i) • G0 = R + c • PK) ∧
    (∀ z' : ι → ℤ, (∑ i ∈ S, z' i) • G0 ≠ R + c • PK →
      ∃ i ∈ S, (z' i) • G0 ≠ D i + (ρ i) • E i + (c * lam i) • Y i) := by
  dsimp only
  have hpart : ∀ i : ι,
      (d i + ρ i * e i + c * lam i * s i) • G0 =
      (d i) • G0 + (ρ i) • ((e i) • G0) + (c * lam i) • ((s i) • G0) := by
    intro i; rw [add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]
  have hpk : ∑ i ∈ S, (c * lam i) • ((s i) • G0) = c • (sk • G0) := by
    calc ∑ i ∈ S, (c * lam i) • ((s i) • G0)
        = ∑ i ∈ S, c • ((lam i * s i) • G0) := by
          refine sum_congr rfl fun i _ => by rw [← mul_zsmul, ← mul_zsmul, mul_assoc]
      _ = c • (∑ i ∈ S, (lam i * s i) • G0) := (zsmul_sum_right S c _).symm
      _ = c • ((∑ i ∈ S, lam i * s i) • G0) := by rw [← sum_zsmul_left]
      _ = c • (sk • G0) := by rw [hsec]
  refine ⟨hpart, ?_, ?_⟩
  · calc (∑ i ∈ S, (d i + ρ i * e i + c * lam i * s i)) • G0
        = ∑ i ∈ S, (d i + ρ i * e i + c * lam i * s i) • G0 := sum_zsmul_left S _ G0
      _ = ∑ i ∈ S, ((d i) • G0 + (ρ i) • ((e i) • G0) + (c * lam i) • ((s i) • G0)) := by
          refine sum_congr rfl fun i _ => hpart i
      _ = (∑ i ∈ S, ((d i) • G0 + (ρ i) • ((e i) • G0))) +
          (∑ i ∈ S, (c * lam i) • ((s i) • G0)) := sum_add_distrib
      _ = (∑ i ∈ S, ((d i) • G0 + (ρ i) • ((e i) • G0))) + c • (sk • G0) := by rw [hpk]
  · intro z' hfail
    by_contra hall
    have hok : ∀ i ∈ S, (z' i) • G0 = (d i) • G0 + (ρ i) • ((e i) • G0) + (c * lam i) • ((s i) • G0) := by
      intro i hi
      by_contra hne
      exact hall ⟨i, hi, hne⟩
    apply hfail
    calc (∑ i ∈ S, z' i) • G0
        = ∑ i ∈ S, (z' i) • G0 := sum_zsmul_left S z' G0
      _ = ∑ i ∈ S, ((d i) • G0 + (ρ i) • ((e i) • G0) + (c * lam i) • ((s i) • G0)) := sum_congr rfl hok
      _ = (∑ i ∈ S, ((d i) • G0 + (ρ i) • ((e i) • G0))) +
          (∑ i ∈ S, (c * lam i) • ((s i) • G0)) := sum_add_distrib
      _ = (∑ i ∈ S, ((d i) • G0 + (ρ i) • ((e i) • G0))) + c • (sk • G0) := by rw [hpk]

end B46E_2
