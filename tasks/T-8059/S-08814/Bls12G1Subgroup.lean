import Mathlib

/-!
# J0-BLS12-Ate.2: BLS12-381 `G₁` Cofactor Clearing, CM Endomorphism `λ = z² - 1` & Bowe's Subgroup Check

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) proving:

1. `bls12_cm_norm_identity`: universal BLS12 identity over `ℤ` for any `z` with
   `3 ∣ (z - 1)`: `4 * p = t ^ 2 + 3 * v ^ 2` and `p + 1 - t = h₁ * r`.
2. `bls12_381_concrete_params`: concrete verification of all parameter identities
   for BLS12-381 (`z = -0xd201000000010000`), including `3 ∣ (z - 1)`,
   `4 * p = t ^ 2 + 3 * v ^ 2`, `p + 1 - t = h₁ * r`, `p % 3 = 1`, `p % 4 = 3`,
   and `Int.gcd h₁ r = 1`.
3. `cm_eigenvalues_poly`: algebraic identities `(z^2 - 1)^2 + (z^2 - 1) + 1 = r`,
   `(-z^2)^2 + (-z^2) + 1 = r`, and `z^2 * (z^2 - 1) + 1 = r`.
4. `j0_cm_endomorphism_on_curve`: if `ω ^ 3 = 1` and `y ^ 2 = x ^ 3 + 4`, then
   `y ^ 2 = (ω * x) ^ 3 + 4`.
5. `cofactor_clearing_in_r_torsion`: if `(h₁ * r) • R = 0`, then `r • (h₁ • R) = 0`.
6. `bowe_subgroup_check_sound`: Bowe (2019) fast `G₁` subgroup check soundness —
   for ANY additive endomorphism `φ : E →+ E` satisfying `φ (φ Q) + φ Q + Q = 0`,
   `(z ^ 2) • φ Q + Q = 0` implies `(z ^ 4 - z ^ 2 + 1) • Q = 0` (zero false accepts).
7. `bowe_subgroup_check_complete`: completeness of Bowe's check on `G₁` points
   satisfying `φ P = (z ^ 2 - 1) • P` and `(z ^ 4 - z ^ 2 + 1) • P = 0`.
8. `bowe_subgroup_check_iff`: exact biconditional on the `φ`-eigenspace.
-/

namespace Bls12G1Subgroup

/-- **Universal BLS12 CM norm and group-order identity**:
for any integer `z` with `z - 1 = 3 * k`, defining `r = z^4 - z^2 + 1`,
`t = z + 1`, `h₁ = 3 * k^2`, `p = h₁ * r + z`, and `v = k * (2 * z^2 - 1)`,
we have `4 * p = t ^ 2 + 3 * v ^ 2` and `p + 1 - t = h₁ * r`. -/
theorem bls12_cm_norm_identity (z k : ℤ) (hk : z - 1 = 3 * k) :
    let r : ℤ := z ^ 4 - z ^ 2 + 1
    let t : ℤ := z + 1
    let h₁ : ℤ := 3 * k ^ 2
    let p : ℤ := h₁ * r + z
    let v : ℤ := k * (2 * z ^ 2 - 1)
    4 * p = t ^ 2 + 3 * v ^ 2 ∧ p + 1 - t = h₁ * r ∧ 3 * h₁ = (z - 1) ^ 2 := by
  have hz : z = 3 * k + 1 := by linear_combination hk
  subst hz
  refine ⟨by ring, by ring, by ring⟩

/-- Concrete BLS12-381 seed `z = -0xd201000000010000`. -/
def bls12Z : ℤ := -0xd201000000010000

/-- Concrete BLS12-381 parameter certification derived solely from `bls12Z`. -/
theorem bls12_381_concrete_params :
    let z : ℤ := bls12Z
    let r : ℤ := z ^ 4 - z ^ 2 + 1
    let t : ℤ := z + 1
    let h₁ : ℤ := (z - 1) ^ 2 / 3
    let p : ℤ := h₁ * r + z
    let v : ℤ := (z - 1) * (2 * z ^ 2 - 1) / 3
    (z - 1) % 3 = 0 ∧
    3 * h₁ = (z - 1) ^ 2 ∧
    4 * p = t ^ 2 + 3 * v ^ 2 ∧
    p + 1 - t = h₁ * r ∧
    p % 3 = 1 ∧
    p % 4 = 3 ∧
    Int.gcd h₁ r = 1 := by
  decide

/-- **CM eigenvalue polynomial identities**: over any commutative ring `R`,
both `λ₁ = z^2 - 1` and `λ₂ = -z^2` satisfy `λ^2 + λ + 1 = z^4 - z^2 + 1`,
and `z^2 * (z^2 - 1) + 1 = z^4 - z^2 + 1`. -/
theorem cm_eigenvalues_poly {R : Type*} [CommRing R] (z : R) :
    let r : R := z ^ 4 - z ^ 2 + 1
    (z ^ 2 - 1) ^ 2 + (z ^ 2 - 1) + 1 = r ∧
    (-z ^ 2) ^ 2 + (-z ^ 2) + 1 = r ∧
    z ^ 2 * (z ^ 2 - 1) + 1 = r := by
  refine ⟨by ring, by ring, by ring⟩

/-- **`j = 0` CM endomorphism preserves `y^2 = x^3 + 4`**:
for any cube root of unity `ω` (`ω ^ 3 = 1`), `(x, y) ↦ (ω * x, y)` maps the
curve `y^2 = x^3 + 4` to itself. -/
theorem j0_cm_endomorphism_on_curve {F : Type*} [CommRing F]
    (ω x y : F) (hω : ω ^ 3 = 1) (hon : y ^ 2 = x ^ 3 + 4) :
    y ^ 2 = (ω * x) ^ 3 + 4 := by
  calc
    y ^ 2 = x ^ 3 + 4 := hon
    _ = 1 * x ^ 3 + 4 := by ring
    _ = ω ^ 3 * x ^ 3 + 4 := by rw [hω]
    _ = (ω * x) ^ 3 + 4 := by ring

/-- **Cofactor clearing lands in the `r`-torsion subgroup**:
if `(h₁ * r) • R = 0`, then `r • (h₁ • R) = 0`. -/
theorem cofactor_clearing_in_r_torsion {E : Type*} [AddCommGroup E]
    (h₁ r : ℤ) (R : E) (hord : (h₁ * r) • R = 0) :
    r • (h₁ • R) = 0 := by
  rw [← mul_zsmul, mul_comm, hord]

/-- **Bowe (2019) fast `G₁` subgroup check — Soundness**:
let `φ : E →+ E` be any additive endomorphism satisfying the Eisenstein relation
`∀ Q, φ (φ Q) + φ Q + Q = 0`. Then for EVERY point `Q : E` (including arbitrary
cofactor-contaminated points), if `(z ^ 2) • φ Q + Q = 0`, then
`(z ^ 4 - z ^ 2 + 1) • Q = 0`.
Proof idea: apply the conjugate Eisenstein operator `([1 - z^2] - [z^2] ∘ φ)`
using `(1 - z^2 - z^2 ω)(1 + z^2 ω) = 1 - z^2 + z^4 = r`. -/
theorem bowe_subgroup_check_sound {E : Type*} [AddCommGroup E]
    (φ : E →+ E) (z : ℤ)
    (hchar : ∀ Q : E, φ (φ Q) + φ Q + Q = 0)
    (Q : E) (hcheck : (z ^ 2) • φ Q + Q = 0) :
    (z ^ 4 - z ^ 2 + 1) • Q = 0 := by
  have h1 : (1 - z ^ 2) • ((z ^ 2) • φ Q + Q) = 0 := by
    rw [hcheck, smul_zero]
  have h2 : (z ^ 2) • φ ((z ^ 2) • φ Q + Q) = 0 := by
    rw [hcheck, map_zero, smul_zero]
  have hφ2 : φ (φ Q) = -φ Q - Q := by
    calc
      φ (φ Q) = φ (φ Q) + φ Q + Q - φ Q - Q := by abel
      _ = 0 - φ Q - Q := by rw [hchar Q]
      _ = -φ Q - Q := by abel
  have hident : (z ^ 4 - z ^ 2 + 1) • Q =
      (1 - z ^ 2) • ((z ^ 2) • φ Q + Q) - (z ^ 2) • φ ((z ^ 2) • φ Q + Q) := by
    rw [map_add, map_zsmul, hφ2]
    module
  rw [hident, h1, h2, sub_self]

/-- **Bowe (2019) fast `G₁` subgroup check — Completeness**:
if `φ P = (z ^ 2 - 1) • P` and `(z ^ 4 - z ^ 2 + 1) • P = 0`, then
`(z ^ 2) • φ P + P = 0`. -/
theorem bowe_subgroup_check_complete {E : Type*} [AddCommGroup E]
    (φ : E →+ E) (z : ℤ) (P : E)
    (heig : φ P = (z ^ 2 - 1) • P)
    (hord : (z ^ 4 - z ^ 2 + 1) • P = 0) :
    (z ^ 2) • φ P + P = 0 := by
  have hident : (z ^ 2) • φ P + P = (z ^ 4 - z ^ 2 + 1) • P := by
    rw [heig]
    module
  rw [hident]
  exact hord

/-- **Exact biconditional for Bowe's `G₁` subgroup check on the `φ`-eigenspace**:
for `φ` satisfying `φ² + φ + 1 = 0` and `φ P = (z^2 - 1) • P`,
`(z ^ 2) • φ P + P = 0 ↔ (z ^ 4 - z ^ 2 + 1) • P = 0`. -/
theorem bowe_subgroup_check_iff {E : Type*} [AddCommGroup E]
    (φ : E →+ E) (z : ℤ)
    (hchar : ∀ Q : E, φ (φ Q) + φ Q + Q = 0)
    (P : E) (heig : φ P = (z ^ 2 - 1) • P) :
    (z ^ 2) • φ P + P = 0 ↔ (z ^ 4 - z ^ 2 + 1) • P = 0 :=
  ⟨bowe_subgroup_check_sound φ z hchar P, bowe_subgroup_check_complete φ z P heig⟩

end Bls12G1Subgroup
