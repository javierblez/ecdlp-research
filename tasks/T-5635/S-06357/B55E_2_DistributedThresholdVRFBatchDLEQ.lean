import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.LinearMap.Basic

namespace B55E_2

open Finset

private theorem sum_smul_left {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (f : ι → F) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, (f i) • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih => rw [sum_insert ha, sum_insert ha, add_smul, ih]

/-- Distributed Threshold `VRF` (`GLOW21` / DDH Randomness Beacon) over ANY `Field F` and `Module F G`:
    Unique Lagrange Aggregation, Per-Share Chaum-Pedersen `DLEQ` & Randomized Batch `DLEQ` Verification. -/
theorem distributed_threshold_vrf_batch_dleq
    {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (G0 H : G) (x lam k c w : ι → F) (xTot : F)
    (hrec : ∑ i ∈ S, lam i * x i = xTot) :
    let PK : ι → G := fun i => x i • G0
    let Y : ι → G := fun i => x i • H
    let A : ι → G := fun i => k i • G0
    let B : ι → G := fun i => k i • H
    let z : ι → F := fun i => k i + c i * x i
    (∑ i ∈ S, lam i • Y i = xTot • H) ∧
    (∑ i ∈ S, lam i • PK i = xTot • G0) ∧
    (∀ i ∈ S, z i • G0 = A i + c i • PK i ∧ z i • H = B i + c i • Y i) ∧
    ((∑ i ∈ S, w i * z i) • G0 = (∑ i ∈ S, w i • A i) + ∑ i ∈ S, (w i * c i) • PK i) ∧
    ((∑ i ∈ S, w i * z i) • H = (∑ i ∈ S, w i • B i) + ∑ i ∈ S, (w i * c i) • Y i) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · rw [← hrec, sum_smul_left]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  · rw [← hrec, sum_smul_left]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_smul]
  · intro i _
    constructor
    · rw [add_smul, mul_smul]
    · rw [add_smul, mul_smul]
  · rw [sum_smul_left, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_add, add_smul, mul_smul, ← mul_assoc, mul_smul]
  · rw [sum_smul_left, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [mul_add, add_smul, mul_smul, ← mul_assoc, mul_smul]

end B55E_2
