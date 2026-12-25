import Mathlib.Tactic

/-!
# T-8702 (`ECDLP.R379.H1`): unified Huff addition preservation over commutative rings

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or syntax extensions) in
namespace `ECDLP.R379`.

For points `(x1, y1)` and `(x2, y2)` on the Huff curve
`H_{a, b} : a * x * (y^2 - 1) = b * y * (x^2 - 1)`, the unified addition
numerators and denominators
  `X3 = (x1 + x2) * (1 + y1 * y2)`, `Dx = (1 + x1 * x2) * (1 - y1 * y2)`,
  `Y3 = (y1 + y2) * (1 + x1 * x2)`, `Dy = (1 - x1 * x2) * (1 + y1 * y2)`
satisfy `a * X3 * Dx * (Y3^2 - Dy^2) = b * Y3 * Dy * (X3^2 - Dx^2)` over any
commutative ring `R`.

We also prove the exact polynomial syzygy, commutativity, neutral element
`(0, 0)`, negation `(-x, -y)`, and field-level affine curve preservation.
-/

namespace ECDLP.R379

/-- Huff curve equation `a * x * (y^2 - 1) = b * y * (x^2 - 1)`. -/
def HuffCurve {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- Unified Huff addition X-numerator. -/
def huffX3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (x1 + x2) * (1 + y1 * y2)

/-- Unified Huff addition X-denominator. -/
def huffDx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 + x1 * x2) * (1 - y1 * y2)

/-- Unified Huff addition Y-numerator. -/
def huffY3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y1 + y2) * (1 + x1 * x2)

/-- Unified Huff addition Y-denominator. -/
def huffDy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 - x1 * x2) * (1 + y1 * y2)

/-- Exact polynomial syzygy multiplier for Huff curve preservation. -/
def huffSyzygy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  1 - x2 ^ 2 - y2 ^ 2 - 3 * x2 ^ 2 * y2 ^ 2
    - x1 * x2 + x1 * x2 ^ 3 - 3 * x1 * x2 * y2 ^ 2 - x1 * x2 ^ 3 * y2 ^ 2
    - y1 * y2 + y1 * y2 ^ 3 - 3 * y1 * x2 ^ 2 * y2 - y1 * x2 ^ 2 * y2 ^ 3
    - 3 * x1 * y1 * x2 * y2 - x1 * y1 * x2 ^ 3 * y2 - x1 * y1 * x2 * y2 ^ 3
    + x1 * y1 * x2 ^ 3 * y2 ^ 3

/-- Exact `CommRing` polynomial syzygy for unified Huff addition preservation. -/
theorem huff_add_syzygy {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R) :
    let X3 := huffX3 x1 y1 x2 y2
    let Dx := huffDx x1 y1 x2 y2
    let Y3 := huffY3 x1 y1 x2 y2
    let Dy := huffDy x1 y1 x2 y2
    let E1 := a * x1 * (y1 ^ 2 - 1) - b * y1 * (x1 ^ 2 - 1)
    let E2 := a * x2 * (y2 ^ 2 - 1) - b * y2 * (x2 ^ 2 - 1)
    a * X3 * Dx * (Y3 ^ 2 - Dy ^ 2) - b * Y3 * Dy * (X3 ^ 2 - Dx ^ 2) =
      (1 + x1 * x2) * (1 + y1 * y2) *
        (huffSyzygy x1 y1 x2 y2 * E1 + huffSyzygy x2 y2 x1 y1 * E2) := by
  dsimp only
  unfold huffX3 huffDx huffY3 huffDy huffSyzygy
  ring

/-- **T-8702 target theorem `ECDLP.R379.H1`**: unified Huff addition preserves
the cleared-denominator curve equation over any commutative ring `R`. -/
theorem H1 {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (h1 : HuffCurve a b x1 y1) (h2 : HuffCurve a b x2 y2) :
    let X3 := huffX3 x1 y1 x2 y2
    let Dx := huffDx x1 y1 x2 y2
    let Y3 := huffY3 x1 y1 x2 y2
    let Dy := huffDy x1 y1 x2 y2
    a * X3 * Dx * (Y3 ^ 2 - Dy ^ 2) = b * Y3 * Dy * (X3 ^ 2 - Dx ^ 2) := by
  dsimp only
  unfold HuffCurve at h1 h2
  have hsyz := huff_add_syzygy a b x1 y1 x2 y2
  dsimp only at hsyz
  have hE1 : a * x1 * (y1 ^ 2 - 1) - b * y1 * (x1 ^ 2 - 1) = 0 := sub_eq_zero.mpr h1
  have hE2 : a * x2 * (y2 ^ 2 - 1) - b * y2 * (x2 ^ 2 - 1) = 0 := sub_eq_zero.mpr h2
  rw [hE1, hE2] at hsyz
  apply sub_eq_zero.mp
  rw [hsyz]
  ring

/-- Commutativity of all four unified Huff addition components. -/
theorem huff_add_comm {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    huffX3 x1 y1 x2 y2 = huffX3 x2 y2 x1 y1 ∧
    huffDx x1 y1 x2 y2 = huffDx x2 y2 x1 y1 ∧
    huffY3 x1 y1 x2 y2 = huffY3 x2 y2 x1 y1 ∧
    huffDy x1 y1 x2 y2 = huffDy x2 y2 x1 y1 := by
  unfold huffX3 huffDx huffY3 huffDy
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- The neutral element `(0, 0)` lies on every Huff curve `H_{a, b}`. -/
theorem huff_zero_on_curve {R : Type*} [CommRing R] (a b : R) :
    HuffCurve a b 0 0 := by
  unfold HuffCurve
  ring

/-- Adding `(0, 0)` on the right acts as the exact identity `(x, 1, y, 1)`. -/
theorem huff_add_zero_right {R : Type*} [CommRing R] (x y : R) :
    huffX3 x y 0 0 = x ∧ huffDx x y 0 0 = 1 ∧
    huffY3 x y 0 0 = y ∧ huffDy x y 0 0 = 1 := by
  unfold huffX3 huffDx huffY3 huffDy
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Negation `(-x, -y)` preserves `H_{a, b}` and collapses `P + (-P)` to `(0, 0)`. -/
theorem huff_neg_and_collapse {R : Type*} [CommRing R] (a b x y : R)
    (h : HuffCurve a b x y) :
    HuffCurve a b (-x) (-y) ∧
    huffX3 x y (-x) (-y) = 0 ∧
    huffY3 x y (-x) (-y) = 0 := by
  unfold HuffCurve at h ⊢
  unfold huffX3 huffY3
  refine ⟨?_, by ring, by ring⟩
  linear_combination -h

/-- Field-level affine curve preservation whenever both denominators are nonzero. -/
theorem huff_add_affine_preserves_curve {K : Type*} [Field K] (a b x1 y1 x2 y2 : K)
    (h1 : HuffCurve a b x1 y1) (h2 : HuffCurve a b x2 y2)
    (hDx : huffDx x1 y1 x2 y2 ≠ 0) (hDy : huffDy x1 y1 x2 y2 ≠ 0) :
    HuffCurve a b
      (huffX3 x1 y1 x2 y2 / huffDx x1 y1 x2 y2)
      (huffY3 x1 y1 x2 y2 / huffDy x1 y1 x2 y2) := by
  unfold HuffCurve
  have hcl := H1 a b x1 y1 x2 y2 h1 h2
  dsimp only at hcl
  set X3 : K := huffX3 x1 y1 x2 y2
  set Dx : K := huffDx x1 y1 x2 y2
  set Y3 : K := huffY3 x1 y1 x2 y2
  set Dy : K := huffDy x1 y1 x2 y2
  have hDx2 : Dx ^ 2 ≠ 0 := pow_ne_zero 2 hDx
  have hDy2 : Dy ^ 2 ≠ 0 := pow_ne_zero 2 hDy
  have hden : Dx ^ 2 * Dy ^ 2 ≠ 0 := mul_ne_zero hDx2 hDy2
  apply mul_right_cancel₀ hden
  calc
    a * (X3 / Dx) * ((Y3 / Dy) ^ 2 - 1) * (Dx ^ 2 * Dy ^ 2)
        = a * X3 * Dx * (Y3 ^ 2 - Dy ^ 2) := by
          rw [div_pow]
          field_simp [hDx, hDy, hDx2, hDy2]
    _ = b * Y3 * Dy * (X3 ^ 2 - Dx ^ 2) := hcl
    _ = b * (Y3 / Dy) * ((X3 / Dx) ^ 2 - 1) * (Dx ^ 2 * Dy ^ 2) := by
          rw [div_pow]
          field_simp [hDx, hDy, hDx2, hDy2]

end ECDLP.R379
