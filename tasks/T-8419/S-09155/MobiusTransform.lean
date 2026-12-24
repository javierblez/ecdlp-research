import Mathlib.Tactic

/-!
# Proposal companion: Möbius transformation composition, inverse, and scaling invariance

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) for fractional linear
transformations `x |-> (a*x + b)/(c*x + d)` over a field.
-/

namespace ECDLP.MobiusTransform

/-- Möbius transformation with matrix entries `(a,b,c,d)`. -/
def mob {F : Type*} [Field F] (a b c d x : F) : F :=
  (a * x + b) / (c * x + d)

/-- Composition of two Möbius transformations corresponds to matrix
multiplication. -/
theorem mob_comp {F : Type*} [Field F]
    (a b c d e f g h x : F)
    (h1 : g * x + h ≠ 0)
    (_h2 : c * ((e * x + f) / (g * x + h)) + d ≠ 0)
    (h3 : (c * e + d * g) * x + (c * f + d * h) ≠ 0) :
    mob a b c d (mob e f g h x) =
      mob (a * e + b * g) (a * f + b * h)
        (c * e + d * g) (c * f + d * h) x := by
  have h1' : x * g + h ≠ 0 := by convert h1 using 1; ring
  have hnum : c * (e * x + f) + d * (g * x + h) ≠ 0 := by
    convert h3 using 1; ring
  have hLnum : a * ((e * x + f) / (g * x + h)) + b =
      (a * (e * x + f) + b * (g * x + h)) / (g * x + h) := by
    field_simp [h1']
  have hLden : c * ((e * x + f) / (g * x + h)) + d =
      (c * (e * x + f) + d * (g * x + h)) / (g * x + h) := by
    field_simp [h1']
  dsimp only [mob]
  rw [hLnum, hLden]
  field_simp [h1', hnum]
  ring

/-- Determinant scaling invariance: multiplying all matrix entries by a
nonzero scalar leaves the Möbius transformation unchanged. -/
theorem mob_scale {F : Type*} [Field F] (s a b c d x : F)
    (hs : s ≠ 0)
    (_hd : c * x + d ≠ 0)
    (_hd' : (s * c) * x + s * d ≠ 0) :
    mob (s * a) (s * b) (s * c) (s * d) x = mob a b c d x := by
  dsimp only [mob]
  field_simp [hs]

/-- Adjugate inverse formula for Möbius transformations. -/
theorem mob_inverse {F : Type*} [Field F]
    (a b c d x : F)
    (hdet : a * d - b * c ≠ 0)
    (hd : c * x + d ≠ 0) :
    mob d (-b) (-c) a (mob a b c d x) = x := by
  have hd' : x * c + d ≠ 0 := by
    have heq : x * c + d = c * x + d := by ring
    rw [heq]
    exact hd
  have hden : -c * ((a * x + b) / (c * x + d)) + a =
      (a * d - b * c) / (c * x + d) := by
    field_simp [hd']
    ring
  have hden_ne : -c * ((a * x + b) / (c * x + d)) + a ≠ 0 := by
    rw [hden]
    exact div_ne_zero hdet hd
  have hnum : d * ((a * x + b) / (c * x + d)) + (-b) =
      ((a * d - b * c) * x) / (c * x + d) := by
    field_simp [hd']
    ring
  dsimp only [mob]
  rw [hnum, hden]
  field_simp [hd, hd', hdet]

end ECDLP.MobiusTransform
