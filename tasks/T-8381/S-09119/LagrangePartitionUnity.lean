import Mathlib.Tactic

/-!
# T-8381 companion: 3-point cleared-denominator Lagrange partition of unity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R370`
proving `ECDLP.R370.H1`: for
`L1 = x2 x3 (x3 - x2)`, `L2 = x3 x1 (x1 - x3)`, `L3 = x1 x2 (x2 - x1)`, and
`D = (x2 - x1)(x3 - x1)(x3 - x2)`,
`L1 + L2 + L3 = D` and
`L1*(a0 + a1 x1 + a2 x1^2) + L2*(a0 + a1 x2 + a2 x2^2)
 + L3*(a0 + a1 x3 + a2 x3^2) = D*a0`.
-/

namespace ECDLP.R370

/-- Cleared-denominator common denominator `D` for 3-point Lagrange
interpolation. -/
def lagD {R : Type*} [CommRing R] (x1 x2 x3 : R) : R :=
  (x2 - x1) * (x3 - x1) * (x3 - x2)

/-- Cleared-denominator Lagrange weight `L1`. -/
def lagL1 {R : Type*} [CommRing R] (_x1 x2 x3 : R) : R :=
  x2 * x3 * (x3 - x2)

/-- Cleared-denominator Lagrange weight `L2`. -/
def lagL2 {R : Type*} [CommRing R] (x1 _x2 x3 : R) : R :=
  x3 * x1 * (x1 - x3)

/-- Cleared-denominator Lagrange weight `L3`. -/
def lagL3 {R : Type*} [CommRing R] (x1 x2 _x3 : R) : R :=
  x1 * x2 * (x2 - x1)

/-- **T-8381 target theorem `ECDLP.R370.H1`**: partition-of-unity identity and
exact secret reconstruction for degree-2 polynomial shares. -/
theorem H1 {R : Type*} [CommRing R] (x1 x2 x3 a0 a1 a2 : R) :
    lagL1 x1 x2 x3 + lagL2 x1 x2 x3 + lagL3 x1 x2 x3 = lagD x1 x2 x3 ∧
    lagL1 x1 x2 x3 * (a0 + a1 * x1 + a2 * x1 ^ 2) +
        lagL2 x1 x2 x3 * (a0 + a1 * x2 + a2 * x2 ^ 2) +
        lagL3 x1 x2 x3 * (a0 + a1 * x3 + a2 * x3 ^ 2) =
      lagD x1 x2 x3 * a0 := by
  constructor <;> (dsimp only [lagL1, lagL2, lagL3, lagD]; ring)

/-- Lagrange partition weights annihilate the linear share coefficient. -/
theorem H1_linear_cancel {R : Type*} [CommRing R] (x1 x2 x3 : R) :
    lagL1 x1 x2 x3 * x1 + lagL2 x1 x2 x3 * x2 +
      lagL3 x1 x2 x3 * x3 = 0 := by
  dsimp only [lagL1, lagL2, lagL3]
  ring

/-- Lagrange partition weights annihilate the quadratic share coefficient. -/
theorem H1_quadratic_cancel {R : Type*} [CommRing R] (x1 x2 x3 : R) :
    lagL1 x1 x2 x3 * x1 ^ 2 + lagL2 x1 x2 x3 * x2 ^ 2 +
      lagL3 x1 x2 x3 * x3 ^ 2 = 0 := by
  dsimp only [lagL1, lagL2, lagL3]
  ring

end ECDLP.R370
