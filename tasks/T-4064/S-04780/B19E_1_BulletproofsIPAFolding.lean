import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.Basic
import Mathlib.Algebra.Module.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B19E_1

open Finset

private lemma fsum_smul {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (f : ι → F) (P : G) :
    (∑ i ∈ S, f i) • P = ∑ i ∈ S, f i • P := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, add_smul, ih, sum_insert ha]

private lemma fsmul_sum {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (c : F) (f : ι → G) :
    c • (∑ i ∈ S, f i) = ∑ i ∈ S, c • f i := by
  classical
  induction S using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [sum_insert ha, smul_add, ih, sum_insert ha]

/-- Core Bulletproofs (Bünz-Bootle-Boneh-Poelstra-Wuille-Maxwell 2018) Inner-Product Argument (IPA)
    recursive halving/folding identity over ANY field `F`, `F`-module `G`, and `Finset ι`:
    for any nonzero Fiat-Shamir challenge `x ≠ 0`, folding `(aL, aR) ↦ x*aL + x⁻¹*aR`,
    `(bL, bR) ↦ x⁻¹*bL + x*bR`, `(GL, GR) ↦ x⁻¹•GL + x•GR`, `(HL, HR) ↦ x•HL + x⁻¹•HR` yields
    the EXACT folded commitment `P' = x^2 • L + P + (x⁻¹)^2 • R`! -/
theorem bulletproofs_ipa_folding_identity {ι F G : Type*} [Field F] [AddCommGroup G] [Module F G]
    (S : Finset ι) (U : G) (GL GR HL HR : ι → G) (aL aR bL bR : ι → F) (x : F) (hx : x ≠ 0) :
    let P := ∑ i ∈ S, (aL i • GL i + aR i • GR i + bL i • HL i + bR i • HR i) +
      (∑ i ∈ S, (aL i * bL i + aR i * bR i)) • U
    let L := ∑ i ∈ S, (aL i • GR i + bR i • HL i) + (∑ i ∈ S, aL i * bR i) • U
    let R := ∑ i ∈ S, (aR i • GL i + bL i • HR i) + (∑ i ∈ S, aR i * bL i) • U
    let a' := fun i => x * aL i + x⁻¹ * aR i
    let b' := fun i => x⁻¹ * bL i + x * bR i
    let G' := fun i => x⁻¹ • GL i + x • GR i
    let H' := fun i => x • HL i + x⁻¹ • HR i
    (∑ i ∈ S, (a' i • G' i + b' i • H' i)) + (∑ i ∈ S, a' i * b' i) • U =
      x ^ 2 • L + P + (x⁻¹) ^ 2 • R := by
  dsimp only
  have hxx : x * x⁻¹ = 1 := mul_inv_cancel₀ hx
  have hxix : x⁻¹ * x = 1 := inv_mul_cancel₀ hx
  -- Step 1: fold the generator-vector sum term-by-term!
  have hvec :
      ∑ i ∈ S, ((x * aL i + x⁻¹ * aR i) • (x⁻¹ • GL i + x • GR i) +
                (x⁻¹ * bL i + x * bR i) • (x • HL i + x⁻¹ • HR i)) =
      x ^ 2 • (∑ i ∈ S, (aL i • GR i + bR i • HL i)) +
      (∑ i ∈ S, (aL i • GL i + aR i • GR i + bL i • HL i + bR i • HR i)) +
      (x⁻¹) ^ 2 • (∑ i ∈ S, (aR i • GL i + bL i • HR i)) := by
    rw [fsmul_sum, fsmul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    rw [smul_add, smul_add, add_smul, add_smul, add_smul, add_smul,
        smul_add, smul_add]
    simp only [smul_smul]
    have c1 : x * aL i * x⁻¹ = aL i := by calc x * aL i * x⁻¹ = (x * x⁻¹) * aL i := by ring
      _ = 1 * aL i := by rw [hxx]
      _ = aL i := by ring
    have c2 : x * aL i * x = x ^ 2 * aL i := by ring
    have c3 : x⁻¹ * aR i * x⁻¹ = (x⁻¹) ^ 2 * aR i := by ring
    have c4 : x⁻¹ * aR i * x = aR i := by calc x⁻¹ * aR i * x = (x⁻¹ * x) * aR i := by ring
      _ = 1 * aR i := by rw [hxix]
      _ = aR i := by ring
    have c5 : x⁻¹ * bL i * x = bL i := by calc x⁻¹ * bL i * x = (x⁻¹ * x) * bL i := by ring
      _ = 1 * bL i := by rw [hxix]
      _ = bL i := by ring
    have c6 : x⁻¹ * bL i * x⁻¹ = (x⁻¹) ^ 2 * bL i := by ring
    have c7 : x * bR i * x = x ^ 2 * bR i := by ring
    have c8 : x * bR i * x⁻¹ = bR i := by calc x * bR i * x⁻¹ = (x * x⁻¹) * bR i := by ring
      _ = 1 * bR i := by rw [hxx]
      _ = bR i := by ring
    rw [c1, c2, c3, c4, c5, c6, c7, c8]
    abel
  -- Step 2: fold the inner-product scalar sum term-by-term!
  have hip :
      ∑ i ∈ S, (x * aL i + x⁻¹ * aR i) * (x⁻¹ * bL i + x * bR i) =
      x ^ 2 * (∑ i ∈ S, aL i * bR i) +
      (∑ i ∈ S, (aL i * bL i + aR i * bR i)) +
      (x⁻¹) ^ 2 * (∑ i ∈ S, aR i * bL i) := by
    rw [mul_sum, mul_sum, ← sum_add_distrib, ← sum_add_distrib]
    refine sum_congr rfl fun i _ => ?_
    calc (x * aL i + x⁻¹ * aR i) * (x⁻¹ * bL i + x * bR i)
        = (x * x⁻¹) * (aL i * bL i + aR i * bR i) +
          x ^ 2 * (aL i * bR i) + (x⁻¹) ^ 2 * (aR i * bL i) := by ring
      _ = 1 * (aL i * bL i + aR i * bR i) +
          x ^ 2 * (aL i * bR i) + (x⁻¹) ^ 2 * (aR i * bL i) := by rw [hxx]
      _ = x ^ 2 * (aL i * bR i) + (aL i * bL i + aR i * bR i) + (x⁻¹) ^ 2 * (aR i * bL i) := by ring
  rw [hvec, hip, add_smul, add_smul, smul_add, smul_add, ← smul_smul, ← smul_smul]
  abel

end B19E_1
