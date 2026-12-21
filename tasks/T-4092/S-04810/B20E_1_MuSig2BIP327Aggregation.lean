import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

namespace B20E_1

open Finset

private lemma fsum_smul {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (f : ι → R) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_smul, ih, sum_insert ha]

private lemma fsum_mul {ι R : Type*} [CommRing R] (S : Finset ι) (f : ι → R) (c : R) :
    (∑ i ∈ S, f i) * c = ∑ i ∈ S, f i * c := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_mul, ih, sum_insert ha]

private lemma fsmul_sum {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (c : R) (f : ι → G) :
    c • (∑ i ∈ S, f i) = ∑ i ∈ S, c • f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, smul_add, ih, sum_insert ha]

/-- Nick-Ruffing-Seurin (CRYPTO 2021 / BIP-327) MuSig2 Two-Round Multi-Signature Verification &
    Aggregation Theorem over ANY `CommRing R`, `R`-module `G`, signer set `S : Finset ι`, and
    multi-nonce set `K : Finset κ`:
    1. Per-signer partial verification: `s_i • P = (∑ j ∈ K, w j • R_{i,j}) + (c * a i) • X_i`.
    2. Aggregated BIP-340 Schnorr verification: `(∑ i ∈ S, s_i) • P = R_grp + c • X_agg`. -/
theorem musig2_bip327_verify_and_agg {ι κ R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (K : Finset κ) (P : G) (c : R)
    (x a : ι → R) (w : κ → R) (r : ι → κ → R) :
    let X := fun i => x i • P
    let X_agg := ∑ i ∈ S, a i • X i
    let R_ij := fun i j => r i j • P
    let R_j := fun j => ∑ i ∈ S, R_ij i j
    let R_grp := ∑ j ∈ K, w j • R_j j
    let s := fun i => (∑ j ∈ K, w j * r i j) + c * a i * x i
    (∀ i, s i • P = (∑ j ∈ K, w j • R_ij i j) + (c * a i) • X i) ∧
    ((∑ i ∈ S, s i) • P = R_grp + c • X_agg) := by
  dsimp only
  have hpart : ∀ i, ((∑ j ∈ K, w j * r i j) + c * a i * x i) • P =
      (∑ j ∈ K, w j • (r i j • P)) + (c * a i) • (x i • P) := by
    intro i
    rw [add_smul, fsum_smul, smul_smul]
    congr 1
    refine sum_congr rfl fun j _ => ?_
    rw [smul_smul]
  refine ⟨hpart, ?_⟩
  rw [fsum_smul]
  calc ∑ i ∈ S, ((∑ j ∈ K, w j * r i j) + c * a i * x i) • P
      = ∑ i ∈ S, ((∑ j ∈ K, w j • (r i j • P)) + (c * a i) • (x i • P)) :=
          sum_congr rfl fun i _ => hpart i
    _ = (∑ i ∈ S, ∑ j ∈ K, w j • (r i j • P)) + ∑ i ∈ S, (c * a i) • (x i • P) :=
          sum_add_distrib
    _ = (∑ j ∈ K, ∑ i ∈ S, w j • (r i j • P)) + ∑ i ∈ S, c • (a i • (x i • P)) := by
          rw [sum_comm]
          congr 1
          refine sum_congr rfl fun i _ => ?_
          rw [smul_smul, smul_smul, smul_smul, mul_assoc]
    _ = (∑ j ∈ K, w j • (∑ i ∈ S, r i j • P)) + c • (∑ i ∈ S, a i • (x i • P)) := by
          rw [← fsmul_sum]
          congr 1
          refine sum_congr rfl fun j _ => (fsmul_sum S (w j) _).symm

end B20E_1
