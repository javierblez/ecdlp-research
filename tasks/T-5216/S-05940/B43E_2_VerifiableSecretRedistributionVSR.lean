import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring

namespace B43E_2

open Finset

private theorem sum_zsmul_left {α G : Type*} [AddCommGroup G]
    (s : Finset α) (f : α → ℤ) (P : G) :
    (∑ i ∈ s, f i) • P = ∑ i ∈ s, (f i) • P := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

private theorem zsmul_sum_right {α G : Type*} [AddCommGroup G]
    (s : Finset α) (c : ℤ) (f : α → G) :
    c • (∑ i ∈ s, f i) = ∑ i ∈ s, c • (f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [zsmul_zero]
  | insert a s ha ih =>
    rw [sum_insert ha, sum_insert ha, zsmul_add, ih]

private theorem my_sum_comm {α β M : Type*} [AddCommMonoid M]
    (s : Finset α) (t : Finset β) (f : α → β → M) :
    ∑ i ∈ s, ∑ j ∈ t, f i j = ∑ j ∈ t, ∑ i ∈ s, f i j := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [sum_insert ha, ih, ← sum_add_distrib]
    refine sum_congr rfl fun j _ => (sum_insert (f := fun i => f i j) ha).symm

/-- Shamir / Desmedt-Jajodia Verifiable Secret Redistribution (`VSR`) across Arbitrary Finite
    Committees `S_old → S_new`: Secret Preservation, Feldman Verification & Public-Key Invariance. -/
theorem verifiable_secret_redistribution_vsr
    {ι κ G : Type*} [AddCommGroup G]
    (S_old : Finset ι) (S_new : Finset κ)
    (G0 : G) (sec : ℤ) (s_old lam : ι → ℤ) (mu : κ → ℤ) (sub : ι → κ → ℤ)
    (hold : ∑ i ∈ S_old, lam i * s_old i = sec)
    (hsub : ∀ i ∈ S_old, ∑ j ∈ S_new, mu j * sub i j = s_old i) :
    let newShare : κ → ℤ := fun j => ∑ i ∈ S_old, lam i * sub i j
    let newCommit : κ → G := fun j => ∑ i ∈ S_old, lam i • ((sub i j) • G0)
    (∑ j ∈ S_new, mu j * newShare j = sec) ∧
    (∀ j : κ, (newShare j) • G0 = newCommit j) ∧
    (∑ j ∈ S_new, mu j • newCommit j = sec • G0) := by
  dsimp only
  have hrec : ∑ j ∈ S_new, mu j * (∑ i ∈ S_old, lam i * sub i j) = sec := by
    calc ∑ j ∈ S_new, mu j * (∑ i ∈ S_old, lam i * sub i j)
        = ∑ j ∈ S_new, ∑ i ∈ S_old, mu j * (lam i * sub i j) := by
          refine sum_congr rfl fun j _ => mul_sum _ _ _
      _ = ∑ i ∈ S_old, ∑ j ∈ S_new, mu j * (lam i * sub i j) := my_sum_comm _ _ _
      _ = ∑ i ∈ S_old, ∑ j ∈ S_new, lam i * (mu j * sub i j) := by
          refine sum_congr rfl fun i _ => sum_congr rfl fun j _ => by ring
      _ = ∑ i ∈ S_old, lam i * (∑ j ∈ S_new, mu j * sub i j) := by
          refine sum_congr rfl fun i _ => (mul_sum _ _ _).symm
      _ = ∑ i ∈ S_old, lam i * s_old i := by
          refine sum_congr rfl fun i hi => by rw [hsub i hi]
      _ = sec := hold
  have hfeld : ∀ j : κ,
      (∑ i ∈ S_old, lam i * sub i j) • G0 = ∑ i ∈ S_old, lam i • ((sub i j) • G0) := by
    intro j
    rw [sum_zsmul_left]
    refine sum_congr rfl fun i _ => mul_zsmul G0 (lam i) (sub i j)
  refine ⟨hrec, hfeld, ?_⟩
  calc ∑ j ∈ S_new, mu j • (∑ i ∈ S_old, lam i • ((sub i j) • G0))
      = ∑ j ∈ S_new, mu j • ((∑ i ∈ S_old, lam i * sub i j) • G0) := by
        refine sum_congr rfl fun j _ => by rw [← hfeld j]
    _ = ∑ j ∈ S_new, (mu j * (∑ i ∈ S_old, lam i * sub i j)) • G0 := by
        refine sum_congr rfl fun j _ => (mul_zsmul G0 (mu j) _).symm
    _ = (∑ j ∈ S_new, mu j * (∑ i ∈ S_old, lam i * sub i j)) • G0 := (sum_zsmul_left _ _ _).symm
    _ = sec • G0 := by rw [hrec]

end B43E_2
