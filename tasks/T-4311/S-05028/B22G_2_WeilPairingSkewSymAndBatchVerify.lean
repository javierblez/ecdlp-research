import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Group.Hom.Instances
import Mathlib.Algebra.Module.Defs

namespace B22G_2

open Finset

private lemma map_fsum {ι G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (e : G1 →+ G2 →+ GT) (I : Finset ι) (f : ι → G1) (Q : G2) :
    e (∑ i ∈ I, f i) Q = ∑ i ∈ I, e (f i) Q := by
  classical
  induction I using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [sum_insert ha, map_add, AddMonoidHom.add_apply, ih, sum_insert ha]

/-- Weil Pairing Alternating-to-Skew-Symmetry & Trivial Self-Pairing Theorem in ANY `R`-module `G`:
    if `e : G →+ G →+ GT` is alternating (`∀ P, e P P = 0`), then:
    1. **Skew-symmetry**: `e P Q = -e Q P` for ALL `P, Q : G`.
    2. **Trivial self-pairing**: `e P (c • P) = 0` for ALL `c : R, P : G`! -/
theorem weil_pairing_alternating_skew_and_self {R G GT : Type*} [CommRing R]
    [AddCommGroup G] [AddCommGroup GT] [Module R G] [Module R GT]
    (e : G →+ G →+ GT)
    (heR : ∀ (c : R) (P Q : G), e P (c • Q) = c • e P Q)
    (halt : ∀ P : G, e P P = 0) :
    (∀ P Q : G, e P Q = -e Q P) ∧ (∀ (c : R) (P : G), e P (c • P) = 0) := by
  constructor
  · intro P Q
    have h0 : e (P + Q) (P + Q) = 0 := halt (P + Q)
    rw [map_add e P Q, AddMonoidHom.add_apply, map_add, map_add, halt P, halt Q, zero_add, add_zero] at h0
    exact eq_neg_of_add_eq_zero_left h0
  · intro c P
    rw [heR, halt P, smul_zero]

/-- Arbitrary-`Finset` Random-Linear Multi-Pairing Batch Verification & Single-Pairing Collapse
    for ANY bilinear pairing `e : G1 →+ G2 →+ GT`:
    1. Weighted batch soundness: `∀ i ∈ I, e (P i) (Q i) = e (R i) (S i)` implies
       `∑ i ∈ I, e (w i • P i) (Q i) = ∑ i ∈ I, e (w i • R i) (S i)`.
    2. Shared-`G2` single-pairing collapse: if `∀ i ∈ I, e (P i) Q = e (R i) Q`, then
       `e (∑ i ∈ I, w i • P i) Q = e (∑ i ∈ I, w i • R i) Q`! -/
theorem multi_pairing_batch_verify {ι R G1 G2 GT : Type*} [CommRing R]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module R G1] [Module R G2] [Module R GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : R) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (I : Finset ι) (w : ι → R) (P R_pt : ι → G1) (Q S_pt : ι → G2) (Q0 : G2) :
    ((∀ i ∈ I, e (P i) (Q i) = e (R_pt i) (S_pt i)) →
      ∑ i ∈ I, e (w i • P i) (Q i) = ∑ i ∈ I, e (w i • R_pt i) (S_pt i)) ∧
    ((∀ i ∈ I, e (P i) Q0 = e (R_pt i) Q0) →
      e (∑ i ∈ I, w i • P i) Q0 = e (∑ i ∈ I, w i • R_pt i) Q0) := by
  constructor
  · intro h
    refine sum_congr rfl fun i hi => ?_
    rw [heL, heL, h i hi]
  · intro h
    rw [map_fsum, map_fsum]
    refine sum_congr rfl fun i hi => ?_
    rw [heL, heL, h i hi]

end B22G_2
