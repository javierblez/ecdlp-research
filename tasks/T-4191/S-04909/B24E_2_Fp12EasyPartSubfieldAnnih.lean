import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B24E_2

def qMul {K : Type*} [Field K] (v : K) (a b : K × K) : K × K :=
  (a.1 * b.1 + v * a.2 * b.2, a.1 * b.2 + a.2 * b.1)

def qConj {K : Type*} [Field K] (a : K × K) : K × K := (a.1, -a.2)
def qNorm {K : Type*} [Field K] (v : K) (a : K × K) : K := a.1 ^ 2 - v * a.2 ^ 2

def qInv {K : Type*} [Field K] (v : K) (a : K × K) : K × K :=
  (a.1 / qNorm v a, -a.2 / qNorm v a)

/-- First stage of final exponentiation `f^(p^6 - 1) = conj(f) * f⁻¹` in `K[w]/(w^2 - v)`. -/
def easyPart {K : Type*} [Field K] (v : K) (f : K × K) : K × K :=
  qMul v (qConj f) (qInv v f)

/-- `F_{p^{12}}/F_{p^6}` Easy-Part Subfield Annihilation & Unitary Norm Theorem over ANY `Field K`:
    1. Every nonzero subfield element `(c0, 0)` maps to `(1, 0)`.
    2. Scaling `f` by ANY nonzero subfield denominator/scalar `(c0, 0)` leaves `easyPart` IDENTICAL!
    3. `easyPart f` ALWAYS has unitary norm `N_{12/6}(easyPart f) = 1`! -/
theorem fp12_easy_part_subfield_annihilation {K : Type*} [Field K] (v c0 : K) (f : K × K)
    (hc0 : c0 ≠ 0) (hf : qNorm v f ≠ 0) :
    (easyPart v (c0, 0) = (1, 0)) ∧
    (easyPart v (qMul v (c0, 0) f) = easyPart v f) ∧
    (qNorm v (easyPart v f) = 1) := by
  unfold qNorm at hf
  refine ⟨?_, ?_, ?_⟩
  · unfold easyPart qMul qConj qInv qNorm; dsimp only
    apply Prod.ext <;> (field_simp; ring)
  · unfold easyPart qMul qConj qInv qNorm; dsimp only
    have hnorm_sf : (c0 * f.1 + v * 0 * f.2) ^ 2 - v * (c0 * f.2 + 0 * f.1) ^ 2 =
        c0 ^ 2 * (f.1 ^ 2 - v * f.2 ^ 2) := by ring
    have hsf_ne : (c0 * f.1 + v * 0 * f.2) ^ 2 - v * (c0 * f.2 + 0 * f.1) ^ 2 ≠ 0 := by
      rw [hnorm_sf]; exact mul_ne_zero (pow_ne_zero 2 hc0) hf
    apply Prod.ext
    · rw [hnorm_sf]; field_simp; ring
    · rw [hnorm_sf]; field_simp; ring
  · unfold qNorm easyPart qMul qConj qInv qNorm; dsimp only
    field_simp; ring

end B24E_2
