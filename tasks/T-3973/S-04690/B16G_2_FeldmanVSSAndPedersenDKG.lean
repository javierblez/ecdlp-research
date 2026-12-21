import Mathlib.Algebra.BigOperators.Group.Finset.Sigma
import Mathlib.Algebra.Module.Defs
import Mathlib.Data.Finset.Range

namespace B16G_2

open Finset

private lemma finset_sum_smul {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (f : ι → R) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_smul, ih, sum_insert ha]

private lemma finset_smul_sum {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (c : R) (f : ι → G) :
    c • (∑ i ∈ S, f i) = ∑ i ∈ S, c • f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, smul_add, ih, sum_insert ha]

/-- Feldman Verifiable Secret Sharing (VSS) verification over ANY `CommRing R`, `R`-module `G`,
    and threshold `t : ℕ`: a polynomial share `s(x) = ∑_{k < t} a_k * x^k` verifies against
    the published elliptic-curve commitments `C_k = a_k • P` via `s(x) • P = ∑_{k < t} x^k • C_k`. -/
theorem feldman_vss_verify {R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (P : G) (t : ℕ) (a : ℕ → R) (x : R) :
    (∑ k ∈ range t, a k * x ^ k) • P = ∑ k ∈ range t, (x ^ k) • (a k • P) := by
  rw [finset_sum_smul]
  refine sum_congr rfl fun k _ => ?_
  rw [smul_smul, mul_comm]

/-- Multi-party Pedersen Distributed Key Generation (DKG) aggregated verification over ANY
    `Finset ι` of honest participants and threshold `t : ℕ`:
    1. Aggregated share `∑_{i ∈ S} ∑_{k < t} a i k * x^k` verifies against aggregated commitments
       `C_k = ∑_{i ∈ S} (a i k • P)` via `s_agg • P = ∑_{k < t} x^k • C_k`.
    2. For `t > 0`, the constant-term commitment `C_0` equals the joint public key `(∑_{i ∈ S} a i 0) • P`. -/
theorem pedersen_dkg_aggregated_verify {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (P : G) (t : ℕ) (a : ι → ℕ → R) (x : R) :
    ((∑ i ∈ S, ∑ k ∈ range t, a i k * x ^ k) • P =
      ∑ k ∈ range t, (x ^ k) • (∑ i ∈ S, a i k • P)) ∧
    ((∑ i ∈ S, a i 0) • P = ∑ i ∈ S, a i 0 • P) := by
  constructor
  · rw [finset_sum_smul]
    calc ∑ i ∈ S, (∑ k ∈ range t, a i k * x ^ k) • P
        = ∑ i ∈ S, ∑ k ∈ range t, (x ^ k) • (a i k • P) := by
            refine sum_congr rfl fun i _ => feldman_vss_verify P t (a i) x
      _ = ∑ k ∈ range t, ∑ i ∈ S, (x ^ k) • (a i k • P) := sum_comm
      _ = ∑ k ∈ range t, (x ^ k) • (∑ i ∈ S, a i k • P) := by
            refine sum_congr rfl fun k _ => (finset_smul_sum S (x ^ k) _).symm
  · exact finset_sum_smul S (fun i => a i 0) P

end B16G_2
