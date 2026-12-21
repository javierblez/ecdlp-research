import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

namespace B19E_2

open Finset

private lemma fsum_smul {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (f : ι → R) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_smul, ih, sum_insert ha]

/-- Komlo-Goldberg (SAC 2020) FROST Threshold Schnorr Signature Verification & Aggregation Theorem
    over ANY `CommRing R`, `R`-module `G`, and arbitrary signing quorum `S : Finset ι`:
    1. Individual share accountability: `z_i • P = D_i + ρ_i • E_i + (lam_i * c) • Y_i`.
    2. Group signature verification: whenever `∑ i ∈ S, lam i * s i = sk`, the single aggregated
       response `z = ∑ i ∈ S, z_i` satisfies standard Schnorr verification `z • P = R_grp + c • (sk • P)`. -/
theorem frost_threshold_schnorr_verify_and_agg {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (P : G) (sk c : R) (s lam d e ρ : ι → R)
    (hrec : ∑ i ∈ S, lam i * s i = sk) :
    let Y := fun i => s i • P
    let D := fun i => d i • P
    let E := fun i => e i • P
    let R_grp := ∑ i ∈ S, (D i + ρ i • E i)
    let z := fun i => d i + ρ i * e i + lam i * s i * c
    (∀ i, z i • P = D i + ρ i • E i + (lam i * c) • Y i) ∧
    ((∑ i ∈ S, z i) • P = R_grp + c • (sk • P)) := by
  dsimp only
  have hpart : ∀ i, (d i + ρ i * e i + lam i * s i * c) • P =
      d i • P + ρ i • (e i • P) + (lam i * c) • (s i • P) := by
    intro i
    rw [add_smul, add_smul, smul_smul, smul_smul]
    congr 1; congr 1; ring
  refine ⟨hpart, ?_⟩
  rw [fsum_smul]
  calc ∑ i ∈ S, (d i + ρ i * e i + lam i * s i * c) • P
      = ∑ i ∈ S, ((d i • P + ρ i • (e i • P)) + (c * (lam i * s i)) • P) := by
          refine sum_congr rfl fun i _ => ?_
          rw [add_smul, add_smul, smul_smul]
          congr 1; congr 1; ring
    _ = (∑ i ∈ S, (d i • P + ρ i • (e i • P))) + ∑ i ∈ S, (c * (lam i * s i)) • P :=
          sum_add_distrib
    _ = (∑ i ∈ S, (d i • P + ρ i • (e i • P))) + (∑ i ∈ S, c * (lam i * s i)) • P := by
          rw [fsum_smul]
    _ = (∑ i ∈ S, (d i • P + ρ i • (e i • P))) + (c * ∑ i ∈ S, lam i * s i) • P := by
          rw [← mul_sum]
    _ = (∑ i ∈ S, (d i • P + ρ i • (e i • P))) + c • (sk • P) := by
          rw [hrec, smul_smul]

end B19E_2
