import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B50G_2

open Finset

private theorem sum_zsmul_left {ι G : Type*} [AddCommGroup G] (S : Finset ι) (f : ι → ℤ) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_zsmul, ih]

def cdsVerify {G : Type*} [AddCommGroup G] (G0 PK C1 C2 A0 B0 A1 B1 : G) (c e0 e1 z0 z1 : ℤ) : Prop :=
  e0 + e1 = c ∧
  z0 • G0 = A0 + e0 • C1 ∧ z0 • PK = B0 + e0 • C2 ∧
  z1 • G0 = A1 + e1 • C1 ∧ z1 • PK = B1 + e1 • (C2 - G0)

/-- Exponential ElGamal Homomorphic Multi-Voter Ballot Tallying & Cramer-Damgård-Schoenmakers
    (CRYPTO 1994) 1-out-of-2 Disjunctive (`v ∈ {0, 1}`) ZK OR-Proof Completeness. -/
theorem homomorphic_elgamal_tally_and_cds_or_proof
    {ι G : Type*} [AddCommGroup G] (S : Finset ι) (G0 : G) (sk : ℤ) :
    let PK := sk • G0
    (∀ r v : ι → ℤ,
      let C1_tot := ∑ i ∈ S, (r i) • G0
      let C2_tot := ∑ i ∈ S, ((v i) • G0 + (r i) • PK)
      C1_tot = (∑ i ∈ S, r i) • G0 ∧
      C2_tot = (∑ i ∈ S, v i) • G0 + (∑ i ∈ S, r i) • PK ∧
      C2_tot - sk • C1_tot = (∑ i ∈ S, v i) • G0) ∧
    (∀ r c w e1 z1 : ℤ,
      let C1 := r • G0; let C2 := r • PK
      let A0 := w • G0; let B0 := w • PK
      let A1 := z1 • G0 - e1 • C1; let B1 := z1 • PK - e1 • (C2 - G0)
      let e0 := c - e1; let z0 := w + e0 * r
      cdsVerify G0 PK C1 C2 A0 B0 A1 B1 c e0 e1 z0 z1) ∧
    (∀ r c w e0 z0 : ℤ,
      let C1 := r • G0; let C2 := G0 + r • PK
      let A0 := z0 • G0 - e0 • C1; let B0 := z0 • PK - e0 • C2
      let A1 := w • G0; let B1 := w • PK
      let e1 := c - e0; let z1 := w + e1 * r
      cdsVerify G0 PK C1 C2 A0 B0 A1 B1 c e0 e1 z0 z1) := by
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · intro r v
    have h1 : ∑ i ∈ S, (r i) • G0 = (∑ i ∈ S, r i) • G0 := (sum_zsmul_left S r G0).symm
    have h2 : ∑ i ∈ S, ((v i) • G0 + (r i) • (sk • G0)) =
        (∑ i ∈ S, v i) • G0 + (∑ i ∈ S, r i) • (sk • G0) := by
      rw [sum_add_distrib, ← sum_zsmul_left, ← sum_zsmul_left]
    refine ⟨h1, h2, ?_⟩
    rw [h1, h2, ← mul_zsmul, ← mul_zsmul, mul_comm sk]; abel
  · intro r c w e1 z1
    unfold cdsVerify
    refine ⟨by ring, ?_, ?_, by abel, by abel⟩
    · rw [add_zsmul, mul_zsmul]
    · rw [add_zsmul, mul_zsmul]
  · intro r c w e0 z0
    unfold cdsVerify
    have hc2 : G0 + r • (sk • G0) - G0 = r • (sk • G0) := by abel
    refine ⟨by ring, by abel, by abel, ?_, ?_⟩
    · rw [add_zsmul, mul_zsmul]
    · rw [hc2, add_zsmul, mul_zsmul]

end B50G_2
