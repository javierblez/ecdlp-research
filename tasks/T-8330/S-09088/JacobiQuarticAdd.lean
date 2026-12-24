import Mathlib.Tactic

/-!
# T-8330 companion: Billet-Joye Jacobi quartic unified addition identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R366`
proving `ECDLP.R366.H1`: the Billet-Joye unified addition law on
`y^2 = d*x^4 + 2*a*x^2 + 1` fixes the neutral element `(0,1)` on both sides,
is commutative, and maps `(x1,y1) + (-x1,y1)` to `(0,1)` on the curve.
-/

namespace ECDLP.R366

/-- Numerator of the Billet-Joye unified addition `x`-coordinate. -/
def jqNx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  x1 * y2 + y1 * x2

/-- Denominator of the Billet-Joye unified addition coordinates. -/
def jqD {R : Type*} [CommRing R] (d x1 x2 : R) : R :=
  1 - d * x1 ^ 2 * x2 ^ 2

/-- Numerator of the Billet-Joye unified addition `y`-coordinate. -/
def jqNy {R : Type*} [CommRing R] (d a x1 y1 x2 y2 : R) : R :=
  (y1 * y2 + 2 * a * x1 * x2) * (1 + d * x1 ^ 2 * x2 ^ 2) +
    2 * d * x1 * x2 * (x1 ^ 2 + x2 ^ 2)

/-- Affine Billet-Joye unified addition on the Jacobi quartic
`y^2 = d*x^4 + 2*a*x^2 + 1`. -/
def jqAdd {F : Type*} [Field F] (d a x1 y1 x2 y2 : F) : F × F :=
  (jqNx x1 y1 x2 y2 / jqD d x1 x2,
    jqNy d a x1 y1 x2 y2 / (jqD d x1 x2) ^ 2)

/-- **T-8330 target theorem `ECDLP.R366.H1`**: neutral element on both sides,
commutativity, and exact negation cancellation to `(0,1)` for the Billet-Joye
unified addition law on `y^2 = d*x^4 + 2*a*x^2 + 1`. -/
theorem H1 {F : Type*} [Field F] (d a x1 y1 x2 y2 : F)
    (hcurve : y1 ^ 2 = d * x1 ^ 4 + 2 * a * x1 ^ 2 + 1)
    (hD : 1 - d * x1 ^ 4 ≠ 0) :
    jqAdd d a 0 1 x1 y1 = (x1, y1) ∧
    jqAdd d a x1 y1 0 1 = (x1, y1) ∧
    jqAdd d a x1 y1 x2 y2 = jqAdd d a x2 y2 x1 y1 ∧
    jqAdd d a (-x1) y1 x1 y1 = (0, 1) := by
  have hleft : jqAdd d a 0 1 x1 y1 = (x1, y1) := by
    apply Prod.ext <;> dsimp only [jqAdd, jqNx, jqD, jqNy] <;> ring
  have hright : jqAdd d a x1 y1 0 1 = (x1, y1) := by
    apply Prod.ext <;> dsimp only [jqAdd, jqNx, jqD, jqNy] <;> ring
  have hcomm : jqAdd d a x1 y1 x2 y2 = jqAdd d a x2 y2 x1 y1 := by
    apply Prod.ext <;> dsimp only [jqAdd, jqNx, jqD, jqNy] <;> ring
  have hny : jqNy d a (-x1) y1 x1 y1 = (jqD d (-x1) x1) ^ 2 := by
    dsimp only [jqNy, jqD]
    linear_combination (1 + d * x1 ^ 4) * hcurve
  have hneg : jqAdd d a (-x1) y1 x1 y1 = (0, 1) := by
    apply Prod.ext
    · dsimp only [jqAdd, jqNx, jqD]
      ring
    · dsimp only [jqAdd]
      rw [hny]
      dsimp only [jqD]
      have hD' : 1 - d * x1 ^ 2 * x1 ^ 2 ≠ 0 := by
        rwa [show 1 - d * x1 ^ 2 * x1 ^ 2 = 1 - d * x1 ^ 4 by ring]
      have hD'' : 1 - d * (-x1) ^ 2 * x1 ^ 2 ≠ 0 := by
        simpa only [neg_sq] using hD'
      exact div_self (pow_ne_zero 2 hD'')
  exact ⟨hleft, hright, hcomm, hneg⟩

/-- Unconditional commutativity of the unified addition formula. -/
theorem jqAdd_comm {F : Type*} [Field F] (d a x1 y1 x2 y2 : F) :
    jqAdd d a x1 y1 x2 y2 = jqAdd d a x2 y2 x1 y1 := by
  apply Prod.ext <;> dsimp only [jqAdd, jqNx, jqD, jqNy] <;> ring

/-- Neutral element behavior on both sides. -/
theorem jqAdd_zero_one {F : Type*} [Field F] (d a x y : F) :
    jqAdd d a 0 1 x y = (x, y) ∧ jqAdd d a x y 0 1 = (x, y) := by
  constructor <;> apply Prod.ext <;> dsimp only [jqAdd, jqNx, jqD, jqNy] <;> ring

end ECDLP.R366
