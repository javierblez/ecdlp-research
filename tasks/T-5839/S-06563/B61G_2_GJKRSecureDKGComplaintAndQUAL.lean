import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B61G_2

open Finset

private theorem sum_smul_vec {α F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (s : Finset α) (f : α → F) (P : G) :
    (∑ i ∈ s, f i) • P = ∑ i ∈ s, f i • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert x s hx ih => rw [sum_insert hx, sum_insert hx, add_smul, ih]

/-- `GJKR` (Gennaro-Jarecki-Krawczyk-Rabin, EUROCRYPT 1999) Secure Unbiasable Distributed Key Generation:
    Phase-1 Pedersen Share Verification, Complaint DLOG Binding, Phase-2 `QUAL` Aggregation & Threshold Recovery. -/
theorem gjkr_secure_dkg_complaint_and_qual
    {ιP ιT F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (QUAL : Finset ιP) (K : Finset ℕ) (h0K : 0 ∈ K)
    (G0 H0 : G) (a b : ιP → ℕ → F) :
    let C : ιP → ℕ → G := fun i k => a i k • G0 + b i k • H0
    let A : ιP → ℕ → G := fun i k => a i k • G0
    let x_joint : F := ∑ i ∈ QUAL, a i 0
    let Y_joint : G := ∑ i ∈ QUAL, A i 0
    (∀ (i : ιP) (x : F),
      (∑ k ∈ K, a i k * x ^ k) • G0 + (∑ k ∈ K, b i k * x ^ k) • H0 = ∑ k ∈ K, x ^ k • C i k) ∧
    (∀ (s1 s1' s2 s2' : F), s1 ≠ s2 →
      s1 • G0 + s1' • H0 = s2 • G0 + s2' • H0 →
      G0 = ((s2' - s1') * (s1 - s2)⁻¹) • H0) ∧
    (Y_joint = x_joint • G0 ∧
      ∀ (u : F), (∑ i ∈ QUAL, ∑ k ∈ K, a i k * u ^ k) • G0 = ∑ i ∈ QUAL, ∑ k ∈ K, u ^ k • A i k) ∧
    (∀ (T : Finset ιT) (u lam : ιT → F),
      (∀ k ∈ K, ∑ j ∈ T, lam j * u j ^ k = if k = 0 then 1 else 0) →
      let x_share : ιT → F := fun j => ∑ i ∈ QUAL, ∑ k ∈ K, a i k * u j ^ k
      (∑ j ∈ T, lam j * x_share j = x_joint) ∧
      (∑ j ∈ T, lam j • (x_share j • G0) = Y_joint)) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro i x
    rw [sum_smul_vec, sum_smul_vec, ← sum_add_distrib]
    refine sum_congr rfl fun k _ => ?_
    rw [smul_add, ← mul_smul, ← mul_smul, mul_comm (x ^ k) (a i k), mul_comm (x ^ k) (b i k)]
  · intro s1 s1' s2 s2' hne heq
    have hdiff : (s1 - s2) • G0 = (s2' - s1') • H0 := by
      rw [sub_smul, sub_smul]
      calc s1 • G0 - s2 • G0 = (s1 • G0 + s1' • H0) - s2 • G0 - s1' • H0 := by abel
        _ = (s2 • G0 + s2' • H0) - s2 • G0 - s1' • H0 := by rw [heq]
        _ = s2' • H0 - s1' • H0 := by abel
    calc G0 = (1 : F) • G0 := (one_smul F G0).symm
      _ = ((s1 - s2)⁻¹ * (s1 - s2)) • G0 := by rw [inv_mul_cancel₀ (sub_ne_zero.mpr hne)]
      _ = (s1 - s2)⁻¹ • ((s1 - s2) • G0) := by rw [mul_smul]
      _ = (s1 - s2)⁻¹ • ((s2' - s1') • H0) := by rw [hdiff]
      _ = ((s2' - s1') * (s1 - s2)⁻¹) • H0 := by rw [← mul_smul, mul_comm]
  · refine ⟨(sum_smul_vec QUAL (fun i => a i 0) G0).symm, ?_⟩
    intro u
    rw [sum_smul_vec]
    refine sum_congr rfl fun i _ => ?_
    rw [sum_smul_vec]
    refine sum_congr rfl fun k _ => ?_
    rw [← mul_smul, mul_comm (u ^ k) (a i k)]
  · intro T u lam hlag
    have hrec : ∑ j ∈ T, lam j * (∑ i ∈ QUAL, ∑ k ∈ K, a i k * u j ^ k) = ∑ i ∈ QUAL, a i 0 := by
      have h1 : ∑ j ∈ T, lam j * (∑ i ∈ QUAL, ∑ k ∈ K, a i k * u j ^ k) =
          ∑ j ∈ T, ∑ i ∈ QUAL, lam j * (∑ k ∈ K, a i k * u j ^ k) := by
        refine sum_congr rfl fun j _ => mul_sum QUAL _ _
      rw [h1, sum_comm]
      refine sum_congr rfl fun i _ => ?_
      have h2 : ∑ j ∈ T, lam j * (∑ k ∈ K, a i k * u j ^ k) =
          ∑ j ∈ T, ∑ k ∈ K, a i k * (lam j * u j ^ k) := by
        refine sum_congr rfl fun j _ => ?_
        rw [mul_sum]
        refine sum_congr rfl fun k _ => by ring
      rw [h2, sum_comm]
      have h3 : ∑ k ∈ K, ∑ j ∈ T, a i k * (lam j * u j ^ k) =
          ∑ k ∈ K, if k = 0 then a i k else 0 := by
        refine sum_congr rfl fun k hk => ?_
        rw [← mul_sum, hlag k hk]
        split_ifs <;> ring
      rw [h3, sum_ite_eq', if_pos h0K]
    refine ⟨hrec, ?_⟩
    have h4 : ∑ j ∈ T, lam j • ((∑ i ∈ QUAL, ∑ k ∈ K, a i k * u j ^ k) • G0) =
        (∑ j ∈ T, lam j * (∑ i ∈ QUAL, ∑ k ∈ K, a i k * u j ^ k)) • G0 := by
      rw [sum_smul_vec]
      refine sum_congr rfl fun j _ => by rw [← mul_smul]
    rw [h4, hrec, sum_smul_vec]

end B61G_2
