import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B36E_1

open Finset

private lemma mul_fsum {α : Type*} (c : ℤ) (S : Finset α) (f : α → ℤ) :
    c * ∑ i ∈ S, f i = ∑ i ∈ S, c * f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, mul_add, ih, sum_insert hx]

private lemma fsum_mul {α : Type*} (S : Finset α) (f : α → ℤ) (c : ℤ) :
    (∑ i ∈ S, f i) * c = ∑ i ∈ S, f i * c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, add_mul, ih, sum_insert hx]

private lemma fsum_comm {α β : Type*} (S : Finset α) (T : Finset β) (f : α → β → ℤ) :
    ∑ i ∈ S, ∑ j ∈ T, f i j = ∑ j ∈ T, ∑ i ∈ S, f i j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp_rw [sum_insert hx, ih, sum_add_distrib]

private lemma zsmul_fsum {G α : Type*} [AddCommGroup G] (S : Finset α) (f : α → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, add_zsmul, ih, sum_insert hx]

/-- Gennaro-Jarecki-Krawczyk-Rabin (EUROCRYPT 1999) Pedersen DKG Aggregated Share Verification,
    Lagrange Joint-Secret Reconstruction & Joint Public-Key Consistency Theorem. -/
theorem pedersen_dkg_gjkr99_verification_and_joint_key {G ι κ : Type*} [AddCommGroup G]
    (G0 H0 : G) (Q : Finset κ) (S : Finset ι) (t : ℕ) (ht : 1 ≤ t)
    (a b : κ → ℕ → ℤ) (x lam : ι → ℤ)
    (hlam0 : ∑ i ∈ S, lam i = 1)
    (hlamk : ∀ k : ℕ, 1 ≤ k → k < t → ∑ i ∈ S, lam i * (x i) ^ k = 0) :
    let C : κ → ℕ → G := fun j k => a j k • G0 + b j k • H0
    let s : ι → ℤ := fun i => ∑ j ∈ Q, ∑ k ∈ range t, a j k * (x i) ^ k
    let s' : ι → ℤ := fun i => ∑ j ∈ Q, ∑ k ∈ range t, b j k * (x i) ^ k
    let Y : G := ∑ j ∈ Q, a j 0 • G0
    (∀ i, s i • G0 + s' i • H0 = ∑ j ∈ Q, ∑ k ∈ range t, (x i) ^ k • C j k) ∧
    (∑ i ∈ S, lam i * s i = ∑ j ∈ Q, a j 0) ∧
    ((∑ i ∈ S, lam i * s i) • G0 = Y) := by
  dsimp only
  have hver : ∀ i, (∑ j ∈ Q, ∑ k ∈ range t, a j k * (x i) ^ k) • G0 +
      (∑ j ∈ Q, ∑ k ∈ range t, b j k * (x i) ^ k) • H0 =
      ∑ j ∈ Q, ∑ k ∈ range t, (x i) ^ k • (a j k • G0 + b j k • H0) := by
    intro i
    rw [zsmul_fsum, zsmul_fsum, ← sum_add_distrib]
    refine sum_congr rfl (fun j _ => ?_)
    rw [zsmul_fsum, zsmul_fsum, ← sum_add_distrib]
    refine sum_congr rfl (fun k _ => ?_)
    rw [zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (a j k), mul_comm (b j k)]
  have hrec : ∑ i ∈ S, lam i * (∑ j ∈ Q, ∑ k ∈ range t, a j k * (x i) ^ k) = ∑ j ∈ Q, a j 0 := by
    have h1 : ∀ i ∈ S, lam i * (∑ j ∈ Q, ∑ k ∈ range t, a j k * (x i) ^ k) =
        ∑ j ∈ Q, ∑ k ∈ range t, lam i * (a j k * (x i) ^ k) := fun i _ => by
      rw [mul_fsum]
      refine sum_congr rfl (fun j _ => mul_fsum _ _ _)
    rw [sum_congr rfl h1, fsum_comm]
    refine sum_congr rfl (fun j _ => ?_)
    rw [fsum_comm]
    have ht' : t = (t - 1) + 1 := by omega
    rw [ht', sum_range_succ']
    have hrest : ∑ k ∈ range (t - 1), ∑ i ∈ S, lam i * (a j (k + 1) * (x i) ^ (k + 1)) = 0 := by
      have hterm : ∀ k ∈ range (t - 1), ∑ i ∈ S, lam i * (a j (k + 1) * (x i) ^ (k + 1)) = 0 := by
        intro k hk
        have hklt : k < t - 1 := mem_range.mp hk
        calc ∑ i ∈ S, lam i * (a j (k + 1) * (x i) ^ (k + 1))
            = ∑ i ∈ S, a j (k + 1) * (lam i * (x i) ^ (k + 1)) := by
                refine sum_congr rfl (fun i _ => by ring)
          _ = a j (k + 1) * ∑ i ∈ S, lam i * (x i) ^ (k + 1) := (mul_fsum _ _ _).symm
          _ = a j (k + 1) * 0 := by rw [hlamk (k + 1) (by omega) (by omega)]
          _ = 0 := mul_zero _
      rw [sum_congr rfl hterm, sum_const_zero]
    rw [hrest, zero_add]
    calc ∑ i ∈ S, lam i * (a j 0 * (x i) ^ 0)
        = ∑ i ∈ S, lam i * a j 0 := by refine sum_congr rfl (fun i _ => by ring)
      _ = (∑ i ∈ S, lam i) * a j 0 := (fsum_mul S lam (a j 0)).symm
      _ = 1 * a j 0 := by rw [hlam0]
      _ = a j 0 := one_mul _
  refine ⟨hver, hrec, ?_⟩
  rw [hrec, zsmul_fsum]

end B36E_1
