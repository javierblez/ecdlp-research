import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B47G_2

open Finset

private theorem sum_zsmul_left {ι G : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

/-- Threshold `t`-of-`n` ElGamal Distributed Decryption Completeness, Chaum-Pedersen `DLEQ` Proof
    Soundness & Misbehavior Blame over ANY `Finset S` and `AddCommGroup G`. -/
theorem threshold_elgamal_decryption_and_dleq
    {ι G : Type*} [AddCommGroup G] (S : Finset ι) (G0 M : G)
    (sk r : ℤ) (s lam : ι → ℤ)
    (hsec : ∑ i ∈ S, lam i * s i = sk) :
    let PK := sk • G0
    let Y : ι → G := fun i => (s i) • G0
    let C1 := r • G0
    let C2 := M + r • PK
    let D : ι → G := fun i => (s i) • C1
    ((∑ i ∈ S, (lam i) • D i) = r • PK ∧ C2 - (∑ i ∈ S, (lam i) • D i) = M) ∧
    (∀ (i : ι) (k c : ℤ),
      let z := k + c * s i
      z • G0 = k • G0 + c • Y i ∧ z • C1 = k • C1 + c • D i) ∧
    (∀ D' : ι → G, C2 - (∑ i ∈ S, (lam i) • D' i) ≠ M → ∃ i ∈ S, D' i ≠ D i) := by
  dsimp only
  have hcomb : ∑ i ∈ S, (lam i) • ((s i) • (r • G0)) = r • (sk • G0) := by
    calc ∑ i ∈ S, (lam i) • ((s i) • (r • G0))
        = ∑ i ∈ S, (lam i * s i) • (r • G0) := by
          refine sum_congr rfl fun i _ => (mul_zsmul _ _ _).symm
      _ = (∑ i ∈ S, lam i * s i) • (r • G0) := (sum_zsmul_left S _ _).symm
      _ = sk • (r • G0) := by rw [hsec]
      _ = r • (sk • G0) := by rw [← mul_zsmul, ← mul_zsmul, mul_comm]
  have hrec : M + r • (sk • G0) - (∑ i ∈ S, (lam i) • ((s i) • (r • G0))) = M := by
    rw [hcomb]; abel
  refine ⟨⟨hcomb, hrec⟩, ?_, ?_⟩
  · intro i k c
    constructor
    · rw [add_zsmul, mul_zsmul]
    · rw [add_zsmul, mul_zsmul]
  · intro D' hfail
    by_contra hno
    have hall : ∀ i ∈ S, D' i = (s i) • (r • G0) := by
      intro i hi
      by_contra hne
      exact hno ⟨i, hi, hne⟩
    apply hfail
    have hsum : ∑ i ∈ S, (lam i) • D' i = ∑ i ∈ S, (lam i) • ((s i) • (r • G0)) :=
      sum_congr rfl fun i hi => by rw [hall i hi]
    rw [hsum, hrec]

end B47G_2
