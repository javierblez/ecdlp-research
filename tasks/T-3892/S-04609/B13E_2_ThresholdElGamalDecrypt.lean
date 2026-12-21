import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B13E_2

open Finset

private theorem sum_zsmul_left {α G : Type*} [AddCommGroup G] (S : Finset α) (c : α → ℤ) (X : G) :
    (∑ i ∈ S, c i) • X = ∑ i ∈ S, c i • X := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, add_zsmul, ih]

/-- Arbitrary-threshold `t`-of-`n` ElGamal Lagrange decryption over ANY `AddCommGroup G`:
    given ciphertext `(C1, C2) = (r•P, M + r•(x•P))`, partial decryptions `D i = s i • C1`, and
    Lagrange weights `L i` satisfying `∑ i ∈ I, L i * s i = d * x`, combining shares recovers
    `d • C2 - ∑ i ∈ I, L i • D i = d • M` without ever exposing `x`. -/
theorem threshold_elgamal_lagrange_decrypt {ι G : Type*} [AddCommGroup G]
    (I : Finset ι) (P M Y C1 C2 : G) (D : ι → G) (L s : ι → ℤ) (r x d : ℤ)
    (hY : Y = x • P) (hC1 : C1 = r • P) (hC2 : C2 = M + r • Y)
    (hD : ∀ i ∈ I, D i = s i • C1)
    (hlag : ∑ i ∈ I, L i * s i = d * x) :
    d • C2 - (∑ i ∈ I, L i • D i) = d • M := by
  have hsum : ∑ i ∈ I, L i • D i = (d * x) • C1 := by
    rw [← hlag, sum_zsmul_left]
    refine Finset.sum_congr rfl (fun i hi => ?_)
    rw [hD i hi, mul_zsmul]
  rw [hsum, hC2, hC1, hY, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  have hcomm : d * r * x = d * x * r := by
    rw [Int.mul_assoc, Int.mul_comm r x, ← Int.mul_assoc]
  rw [hcomm]
  abel

end B13E_2
