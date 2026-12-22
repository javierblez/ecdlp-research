import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B34C_2

open Finset

private lemma mul_fsum {ι : Type*} (a : ℤ) (S : Finset ι) (f : ι → ℤ) :
    a * ∑ i ∈ S, f i = ∑ i ∈ S, a * f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, mul_add, ih, sum_insert hx]

private lemma fsum_comm {ι κ : Type*} (S : Finset ι) (T : Finset κ) (f : ι → κ → ℤ) :
    ∑ i ∈ S, ∑ j ∈ T, f i j = ∑ j ∈ T, ∑ i ∈ S, f i j := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => simp_rw [sum_insert hx, ih, sum_add_distrib]

private lemma zsmul_fsum {G ι : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, add_zsmul, ih, sum_insert hx]

/-- Herzberg-Jarecki-Krawczyk-Yung (CRYPTO 1995) Proactive Secret-Share Refreshing Secret Invariance
    & Feldman VSS Verification Theorem over arbitrary `Finset`s and ANY `AddCommGroup G`. -/
theorem herzberg_proactive_secret_sharing_and_vss {G ι κ : Type*} [AddCommGroup G]
    (G0 : G) (S : Finset ι) (D : Finset κ)
    (lam s : ι → ℤ) (δ : κ → ι → ℤ) (secret : ℤ)
    (hrec : ∑ i ∈ S, lam i * s i = secret)
    (hzero : ∀ j ∈ D, ∑ i ∈ S, lam i * δ j i = 0) :
    let s' : ι → ℤ := fun i => s i + ∑ j ∈ D, δ j i
    let C : ι → G := fun i => s i • G0
    (∑ i ∈ S, lam i * s' i = secret) ∧
    (∀ i, s' i • G0 = C i + ∑ j ∈ D, δ j i • G0) ∧
    (∑ i ∈ S, lam i • (s' i • G0) = secret • G0) := by
  dsimp only
  have hinv : ∑ i ∈ S, lam i * (s i + ∑ j ∈ D, δ j i) = secret := by
    have hsplit : ∑ i ∈ S, lam i * (s i + ∑ j ∈ D, δ j i) =
        (∑ i ∈ S, lam i * s i) + ∑ i ∈ S, ∑ j ∈ D, lam i * δ j i := by
      have hterm : ∀ i ∈ S, lam i * (s i + ∑ j ∈ D, δ j i) =
          lam i * s i + ∑ j ∈ D, lam i * δ j i := fun i _ => by
        rw [mul_add, mul_fsum]
      rw [sum_congr rfl hterm, sum_add_distrib]
    rw [hsplit, hrec, fsum_comm]
    have hsum0 : ∑ j ∈ D, ∑ i ∈ S, lam i * δ j i = 0 := by
      rw [sum_congr rfl (fun j hj => hzero j hj), sum_const_zero]
    rw [hsum0, add_zero]
  refine ⟨hinv, ?_, ?_⟩
  · intro i
    rw [add_zsmul, zsmul_fsum]
  · calc ∑ i ∈ S, lam i • ((s i + ∑ j ∈ D, δ j i) • G0)
        = ∑ i ∈ S, (lam i * (s i + ∑ j ∈ D, δ j i)) • G0 := by
            refine sum_congr rfl (fun i _ => ?_); rw [← mul_zsmul]
      _ = (∑ i ∈ S, lam i * (s i + ∑ j ∈ D, δ j i)) • G0 := (zsmul_fsum S _ G0).symm
      _ = secret • G0 := by rw [hinv]

end B34C_2
