import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Abel

namespace B36E_2

open Finset

private lemma zsmul_fsum {G ι : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert x s hx ih => rw [sum_insert hx, add_zsmul, ih, sum_insert hx]

/-- Distributed `t`-of-`n` Threshold ElGamal Lagrange Decryption, Homomorphic Decryption &
    Chaum-Pedersen Partial-Decryption Share-Proof Completeness Theorem over ANY `AddCommGroup G`. -/
theorem threshold_elgamal_lagrange_decryption_and_dleq {G ι : Type*} [AddCommGroup G]
    (G0 M M' : G) (S : Finset ι) (sk r r' : ℤ) (s lam : ι → ℤ)
    (hrec : ∑ i ∈ S, lam i * s i = sk) :
    let Y := sk • G0
    let C1 := r • G0
    let C2 := M + r • Y
    let C1' := r' • G0
    let C2' := M' + r' • Y
    let D : ι → G := fun i => s i • C1
    (∑ i ∈ S, lam i • D i = r • Y) ∧
    (C2 - ∑ i ∈ S, lam i • D i = M) ∧
    ((C2 + C2') - ∑ i ∈ S, lam i • (s i • (C1 + C1')) = M + M') ∧
    (∀ (i : ι) (k c : ℤ),
      (k + c * s i) • G0 = k • G0 + c • (s i • G0) ∧
      (k + c * s i) • C1 = k • C1 + c • D i) := by
  dsimp only
  have hcomb : ∀ P : G, ∑ i ∈ S, lam i • (s i • P) = sk • P := fun P => by
    calc ∑ i ∈ S, lam i • (s i • P)
        = ∑ i ∈ S, (lam i * s i) • P := by
            refine sum_congr rfl (fun i _ => (mul_zsmul P (lam i) (s i)).symm)
      _ = (∑ i ∈ S, lam i * s i) • P := (zsmul_fsum S _ P).symm
      _ = sk • P := by rw [hrec]
  have hD : ∑ i ∈ S, lam i • (s i • (r • G0)) = r • (sk • G0) := by
    rw [hcomb (r • G0), ← mul_zsmul, ← mul_zsmul, mul_comm]
  refine ⟨hD, ?_, ?_, ?_⟩
  · rw [hD]; abel
  · rw [hcomb (r • G0 + r' • G0), zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
        mul_comm sk r, mul_comm sk r']
    abel
  · intro i k c
    exact ⟨by rw [add_zsmul, mul_zsmul], by rw [add_zsmul, mul_zsmul]⟩

end B36E_2
