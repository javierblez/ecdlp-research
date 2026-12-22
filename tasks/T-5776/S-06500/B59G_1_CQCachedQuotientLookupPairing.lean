import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic
import Mathlib.Tactic.Ring

namespace B59G_1

open Finset

/-- `cq` (Eagen-Fiore-Gabizon 2022) Cached-Quotient Preprocessed Lookup Argument over ANY `Field F`
    and Bilinear Pairing `e : G1 → G2 → GT`:
    LogUp Completeness, Sparse-Support Zero-Skipping (`O(n)` Prover!), Cached-Quotient Identity & Pairing Check. -/
theorem cq_cached_quotient_lookup_pairing
    {ιT ιF F G1 G2 GT : Type*} [DecidableEq ιT] [Field F] [DecidableEq F]
    [AddCommGroup G1] [Module F G1] [AddCommGroup G2] [Module F G2] [CommGroup GT]
    (IT : Finset ιT) (IF : Finset ιF)
    (T : ιT → F) (f : ιF → F) (idx : ιF → ιT)
    (hidx : ∀ j ∈ IF, idx j ∈ IT ∧ f j = T (idx j))
    (β T_tau ZV : F) (hβ : ∀ i ∈ IT, T i + β ≠ 0)
    (L Q : ιT → F) (hcache : ∀ i ∈ IT, L i * (T_tau - T i) = Q i * ZV)
    (g1 : G1) (g2 : G2) (e : G1 → G2 → GT)
    (haddL : ∀ P Q' R, e (P + Q') R = e P R * e Q' R)
    (hpow : ∀ (a b : F), e (a • g1) (b • g2) = e ((a * b) • g1) g2) :
    let m : ιT → F := fun i => ∑ j ∈ IF, if idx j = i then (1 : F) else 0
    let A : ιT → F := fun i => m i * (T i + β)⁻¹
    let S : Finset ιT := IT.filter (fun i => m i ≠ 0)
    (∑ i ∈ IT, A i = ∑ j ∈ IF, (f j + β)⁻¹) ∧
    (∀ h : ιT → F, ∑ i ∈ IT, A i * h i = ∑ i ∈ S, A i * h i) ∧
    ((∑ i ∈ S, A i * L i) * (T_tau + β) - (∑ i ∈ S, m i * L i) = (∑ i ∈ S, A i * Q i) * ZV) ∧
    (let C_A : G1 := (∑ i ∈ S, A i * L i) • g1
     let C_m : G1 := (∑ i ∈ S, m i * L i) • g1
     let C_QA : G1 := (∑ i ∈ S, A i * Q i) • g1
     e C_A ((T_tau + β) • g2) = e C_m g2 * e C_QA (ZV • g2)) := by
  dsimp only
  set m : ιT → F := fun i => ∑ j ∈ IF, if idx j = i then (1 : F) else 0
  set A : ιT → F := fun i => m i * (T i + β)⁻¹
  set S : Finset ιT := IT.filter (fun i => m i ≠ 0)
  have hlogup : ∑ i ∈ IT, A i = ∑ j ∈ IF, (f j + β)⁻¹ := by
    have h1 : ∑ i ∈ IT, A i = ∑ i ∈ IT, ∑ j ∈ IF, (if idx j = i then (1 : F) else 0) * (T i + β)⁻¹ := by
      refine sum_congr rfl fun i _ => ?_
      dsimp only [A, m]; rw [sum_mul]
    rw [h1, sum_comm]
    refine sum_congr rfl fun j hj => ?_
    obtain ⟨hmem, hfeq⟩ := hidx j hj
    have hite : ∀ i : ιT, (if idx j = i then (1 : F) else 0) * (T i + β)⁻¹ =
        if i = idx j then (T i + β)⁻¹ else 0 := fun i => by
      by_cases h : idx j = i
      · simp [h]
      · have h' : i ≠ idx j := Ne.symm h
        simp [h, h']
    simp_rw [hite, sum_ite_eq', if_pos hmem, hfeq]
  have hsparse : ∀ h : ιT → F, ∑ i ∈ IT, A i * h i = ∑ i ∈ S, A i * h i := by
    intro h
    symm
    refine sum_subset (filter_subset _ IT) fun i hi hnot => ?_
    have hm0 : m i = 0 := by
      by_contra hne
      exact hnot (mem_filter.mpr ⟨hi, hne⟩)
    dsimp only [A]; rw [hm0, zero_mul, zero_mul]
  have hpoly : (∑ i ∈ S, A i * L i) * (T_tau + β) - (∑ i ∈ S, m i * L i) = (∑ i ∈ S, A i * Q i) * ZV := by
    rw [sum_mul, sum_mul, ← sum_sub_distrib]
    refine sum_congr rfl fun i hi => ?_
    have hiT : i ∈ IT := (mem_filter.mp hi).1
    have hAm : A i * (T i + β) = m i := by
      dsimp only [A]; rw [mul_assoc, inv_mul_cancel₀ (hβ i hiT), mul_one]
    calc A i * L i * (T_tau + β) - m i * L i
        = A i * (L i * (T_tau - T i)) + L i * (A i * (T i + β) - m i) := by ring
      _ = A i * (Q i * ZV) + L i * 0 := by rw [hcache i hiT, hAm, sub_self]
      _ = A i * Q i * ZV := by ring
  refine ⟨hlogup, hsparse, hpoly, ?_⟩
  set a_val := ∑ i ∈ S, A i * L i
  set m_val := ∑ i ∈ S, m i * L i
  set q_val := ∑ i ∈ S, A i * Q i
  have heq : a_val * (T_tau + β) = m_val + q_val * ZV := by
    calc a_val * (T_tau + β) = m_val + (a_val * (T_tau + β) - m_val) := by ring
      _ = m_val + q_val * ZV := by rw [hpoly]
  rw [hpow a_val (T_tau + β), hpow q_val ZV, heq, add_smul, haddL]

end B59G_1
