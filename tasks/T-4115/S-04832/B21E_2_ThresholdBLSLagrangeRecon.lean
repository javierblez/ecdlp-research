import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B21E_2

open Finset

private lemma fsum_smul {ι R G : Type*} [CommRing R] [AddCommGroup G] [Module R G]
    (S : Finset ι) (f : ι → R) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_smul, ih, sum_insert ha]

/-- Boldyreva (PKC 2003) Threshold BLS Lagrange Signature Reconstruction Theorem over ANY `CommRing R`,
    arbitrary quorum `S : Finset ι`, and ANY bilinear pairing `e : G1 →+ G2 →+ GT`:
    if `∑ i ∈ S, lam i * sk i = sk0`, then the Lagrange-interpolated signature `σ = ∑ lam i • (sk i • H_m)`
    equals `sk0 • H_m`, verifies against `PK0 = sk0 • G2`, AND `∑ lam i • PK_i = PK0`! -/
theorem threshold_bls_lagrange_verify {ι R G1 G2 GT : Type*} [CommRing R]
    [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    [Module R G1] [Module R G2] [Module R GT]
    (e : G1 →+ G2 →+ GT)
    (heL : ∀ (c : R) (P : G1) (Q : G2), e (c • P) Q = c • e P Q)
    (heR : ∀ (c : R) (P : G1) (Q : G2), e P (c • Q) = c • e P Q)
    (S : Finset ι) (H_m : G1) (G2_gen : G2) (sk0 : R) (lam sk : ι → R)
    (hinterp : ∑ i ∈ S, lam i * sk i = sk0) :
    let σ_i := fun i => sk i • H_m
    let PK_i := fun i => sk i • G2_gen
    let σ := ∑ i ∈ S, lam i • σ_i i
    (σ = sk0 • H_m) ∧
    (∑ i ∈ S, lam i • PK_i i = sk0 • G2_gen) ∧
    (e σ G2_gen = e H_m (sk0 • G2_gen)) := by
  dsimp only
  have hσ : ∑ i ∈ S, lam i • (sk i • H_m) = sk0 • H_m := by
    rw [← hinterp, fsum_smul]
    exact sum_congr rfl fun i _ => smul_smul (lam i) (sk i) H_m
  have hPK : ∑ i ∈ S, lam i • (sk i • G2_gen) = sk0 • G2_gen := by
    rw [← hinterp, fsum_smul]
    exact sum_congr rfl fun i _ => smul_smul (lam i) (sk i) G2_gen
  refine ⟨hσ, hPK, ?_⟩
  rw [hσ, heL, heR]

/-- Explicit 2-of-`n` and 3-of-`n` Shamir Lagrange Partition-of-Unity (`∑ L_i(0) = 1`) and
    Exact Secret Recovery (`∑ L_i(0) * f(x_i) = a0`) over ANY `Field F` for distinct evaluation points. -/
theorem lagrange_2_and_3_secret_recovery {F : Type*} [Field F]
    (x1 x2 x3 a0 a1 a2 : F)
    (h12 : x2 - x1 ≠ 0) (h13 : x3 - x1 ≠ 0) (h23 : x3 - x2 ≠ 0) :
    let L2_1 := x2 / (x2 - x1)
    let L2_2 := -x1 / (x2 - x1)
    let L3_1 := (x2 * x3) / ((x2 - x1) * (x3 - x1))
    let L3_2 := -(x1 * x3) / ((x2 - x1) * (x3 - x2))
    let L3_3 := (x1 * x2) / ((x3 - x1) * (x3 - x2))
    (L2_1 + L2_2 = 1) ∧
    (L2_1 * (a0 + a1 * x1) + L2_2 * (a0 + a1 * x2) = a0) ∧
    (L3_1 + L3_2 + L3_3 = 1) ∧
    (L3_1 * (a0 + a1 * x1 + a2 * x1 ^ 2) + L3_2 * (a0 + a1 * x2 + a2 * x2 ^ 2) +
      L3_3 * (a0 + a1 * x3 + a2 * x3 ^ 2) = a0) := by
  dsimp only
  refine ⟨?_, ?_, ?_, ?_⟩ <;> (field_simp; ring)

end B21E_2
