import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring

namespace B20E_2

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

/-- Kate-Zaverucha-Goldberg (ASIACRYPT 2010 / Ethereum EIP-4844) KZG10 single-point opening check
    in ANY bilinear pairing `e : G1 →+ G2 →+ GT` over ANY `CommRing R`:
    if `p_τ - y = q_τ * (τ - z)`, then `e (p_τ • G1 - y • G1) G2 = e (q_τ • G1) (τ • G2 - z • G2)`. -/
theorem kzg10_single_opening_verify {R G1 G2 GT : Type*} [CommRing R]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module R G1] [Module R G2] [Module R GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : R) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (heR : ∀ (c : R) (P : G1) (Q : G2), e P (c • Q) = c • e P Q)
    (G1_gen : G1) (G2_gen : G2) (τ z p_τ y q_τ : R)
    (hdiv : p_τ - y = q_τ * (τ - z)) :
    e (p_τ • G1_gen - y • G1_gen) G2_gen = e (q_τ • G1_gen) (τ • G2_gen - z • G2_gen) := by
  rw [← sub_smul, ← sub_smul, heL, heL, heR, smul_smul, hdiv]

/-- Batched KZG10 multi-polynomial opening verification over arbitrary `Finset ι` (Plonk / EIP-4844):
    if each polynomial `i ∈ S` satisfies `p i - y i = q i * (τ - z)` at shared point `z`, then
    for ANY challenge weights `γ : ι → R`, the SINGLE batched pairing check verifies ALL openings! -/
theorem kzg10_batched_opening_verify {ι R G1 G2 GT : Type*} [CommRing R]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module R G1] [Module R G2] [Module R GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : R) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (heR : ∀ (c : R) (P : G1) (Q : G2), e P (c • Q) = c • e P Q)
    (S : Finset ι) (G1_gen : G1) (G2_gen : G2) (τ z : R)
    (p y q γ : ι → R) (hdiv : ∀ i ∈ S, p i - y i = q i * (τ - z)) :
    let C := fun i => p i • G1_gen
    let π := fun i => q i • G1_gen
    e ((∑ i ∈ S, γ i • C i) - (∑ i ∈ S, γ i * y i) • G1_gen) G2_gen =
      e (∑ i ∈ S, γ i • π i) (τ • G2_gen - z • G2_gen) := by
  dsimp only
  have hC : ∑ i ∈ S, γ i • (p i • G1_gen) = (∑ i ∈ S, γ i * p i) • G1_gen := by
    rw [fsum_smul]
    exact sum_congr rfl fun i _ => smul_smul (γ i) (p i) G1_gen
  have hπ : ∑ i ∈ S, γ i • (q i • G1_gen) = (∑ i ∈ S, γ i * q i) • G1_gen := by
    rw [fsum_smul]
    exact sum_congr rfl fun i _ => smul_smul (γ i) (q i) G1_gen
  rw [hC, hπ]
  refine kzg10_single_opening_verify e heL heR G1_gen G2_gen τ z
    (∑ i ∈ S, γ i * p i) (∑ i ∈ S, γ i * y i) (∑ i ∈ S, γ i * q i) ?_
  rw [← sum_sub_distrib, fsum_mul]
  refine sum_congr rfl fun i hi => ?_
  calc γ i * p i - γ i * y i = γ i * (p i - y i) := by ring
    _ = γ i * (q i * (τ - z)) := by rw [hdiv i hi]
    _ = (γ i * q i) * (τ - z) := by ring

end B20E_2
