import Mathlib.Tactic

/-!
# T-8560 (`ECDLP.R1029.H1`): Huff's model unified addition, identity, negation, commutativity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R1029`.  For Huff's elliptic-curve model
`H_{a,b} : a*x*(y^2 - 1) = b*y*(x^2 - 1)` over any commutative ring:
- identity `O=(0,0)` on curve; negation `(-x,-y)` preserves the curve;
- unified addition numerators/denominators `Nx,Dx,Ny,Dy` are commutative;
- cleared-denominator curve-preservation polynomial identity over any
  `CommRing`;
- over any `Field`, with `Dx != 0` and `Dy != 0`, `(Nx/Dx, Ny/Dy)` lies on
  `H_{a,b}`, and `P + O = P`, `P + (-P) = O` under the stated nondegeneracy.
-/

namespace ECDLP.R1029

/-- Huff curve equation `a*x*(y^2 - 1) = b*y*(x^2 - 1)`. -/
def huffEq {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  a * x * (y ^ 2 - 1) = b * y * (x ^ 2 - 1)

/-- Unified addition x numerator. -/
def huffNx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (x1 + x2) * (1 + y1 * y2)

/-- Unified addition x denominator. -/
def huffDx {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 + x1 * x2) * (1 - y1 * y2)

/-- Unified addition y numerator. -/
def huffNy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (y1 + y2) * (1 + x1 * x2)

/-- Unified addition y denominator. -/
def huffDy {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  (1 - x1 * x2) * (1 + y1 * y2)

/-- Unified addition x-coordinate over a field. -/
def huffAddX {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  huffNx x1 y1 x2 y2 / huffDx x1 y1 x2 y2

/-- Unified addition y-coordinate over a field. -/
def huffAddY {K : Type*} [Field K] (x1 y1 x2 y2 : K) : K :=
  huffNy x1 y1 x2 y2 / huffDy x1 y1 x2 y2

/-- Identity `(0,0)` lies on `H_{a,b}`. -/
theorem huff_identity {R : Type*} [CommRing R] (a b : R) :
    huffEq a b 0 0 := by
  dsimp only [huffEq]
  ring

/-- Negation `(-x,-y)` preserves the Huff curve. -/
theorem huff_neg {R : Type*} [CommRing R] (a b x y : R)
    (h : huffEq a b x y) :
    huffEq a b (-x) (-y) := by
  dsimp only [huffEq] at h ⊢
  linear_combination -h

/-- Commutativity of the unified numerators/denominators. -/
theorem huff_add_comm {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    huffNx x1 y1 x2 y2 = huffNx x2 y2 x1 y1 ∧
    huffDx x1 y1 x2 y2 = huffDx x2 y2 x1 y1 ∧
    huffNy x1 y1 x2 y2 = huffNy x2 y2 x1 y1 ∧
    huffDy x1 y1 x2 y2 = huffDy x2 y2 x1 y1 := by
  dsimp only [huffNx, huffDx, huffNy, huffDy]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- Cleared-denominator curve preservation over any commutative ring. -/
theorem huff_curve_cleared {R : Type*} [CommRing R] (a b x1 y1 x2 y2 : R)
    (h1 : huffEq a b x1 y1) (h2 : huffEq a b x2 y2) :
    a * huffNx x1 y1 x2 y2 * huffDx x1 y1 x2 y2 *
        ((huffNy x1 y1 x2 y2) ^ 2 - (huffDy x1 y1 x2 y2) ^ 2) =
      b * huffNy x1 y1 x2 y2 * huffDy x1 y1 x2 y2 *
        ((huffNx x1 y1 x2 y2) ^ 2 - (huffDx x1 y1 x2 y2) ^ 2) := by
  dsimp only [huffEq, huffNx, huffDx, huffNy, huffDy] at h1 h2 ⊢
  linear_combination
    ((1 + x1 * x2) * (1 + y1 * y2) *
      (x1 * x2 ^ 3 * y1 * y2 ^ 3 - x1 * x2 ^ 3 * y1 * y2 -
        x1 * x2 ^ 3 * y2 ^ 2 + x1 * x2 ^ 3 - x1 * x2 * y1 * y2 ^ 3 -
        3 * x1 * x2 * y1 * y2 - 3 * x1 * x2 * y2 ^ 2 - x1 * x2 -
        x2 ^ 2 * y1 * y2 ^ 3 - 3 * x2 ^ 2 * y1 * y2 -
        3 * x2 ^ 2 * y2 ^ 2 - x2 ^ 2 + y1 * y2 ^ 3 - y1 * y2 -
        y2 ^ 2 + 1)) * h1 +
    ((1 + x1 * x2) * (1 + y1 * y2) *
      (x1 ^ 3 * x2 * y1 ^ 3 * y2 - x1 ^ 3 * x2 * y1 ^ 2 -
        x1 ^ 3 * x2 * y1 * y2 + x1 ^ 3 * x2 - x1 ^ 2 * y1 ^ 3 * y2 -
        3 * x1 ^ 2 * y1 ^ 2 - 3 * x1 ^ 2 * y1 * y2 - x1 ^ 2 -
        x1 * x2 * y1 ^ 3 * y2 - 3 * x1 * x2 * y1 ^ 2 -
        3 * x1 * x2 * y1 * y2 - x1 * x2 + y1 ^ 3 * y2 -
        y1 ^ 2 - y1 * y2 + 1)) * h2

/-- Adding the identity `(0,0)` leaves a Huff point unchanged. -/
theorem huff_add_zero {K : Type*} [Field K] (x y : K) :
    huffAddX x y 0 0 = x ∧ huffAddY x y 0 0 = y := by
  dsimp only [huffAddX, huffAddY, huffNx, huffDx, huffNy, huffDy]
  constructor <;> simp

/-- Adding `-(x,y)=(-x,-y)` gives the identity `(0,0)` (under the stated
nondegeneracy `1 - x^2 != 0`, `1 - y^2 != 0`). -/
theorem huff_add_neg {K : Type*} [Field K] (x y : K)
    (_hx : 1 - x ^ 2 ≠ 0) (_hy : 1 - y ^ 2 ≠ 0) :
    huffAddX x y (-x) (-y) = 0 ∧ huffAddY x y (-x) (-y) = 0 := by
  dsimp only [huffAddX, huffAddY, huffNx, huffDx, huffNy, huffDy]
  constructor <;> simp

/-- Field-level Huff addition curve preservation: if `P1,P2` lie on
`H_{a,b}` and both `Dx,Dy` are nonzero, then `(Nx/Dx, Ny/Dy)` lies on
`H_{a,b}`. -/
theorem huff_add_on_curve_field {K : Type*} [Field K]
    (a b x1 y1 x2 y2 : K)
    (h1 : huffEq a b x1 y1) (h2 : huffEq a b x2 y2)
    (hDx : huffDx x1 y1 x2 y2 ≠ 0)
    (hDy : huffDy x1 y1 x2 y2 ≠ 0) :
    huffEq a b (huffAddX x1 y1 x2 y2) (huffAddY x1 y1 x2 y2) := by
  have hclear := huff_curve_cleared a b x1 y1 x2 y2 h1 h2
  dsimp only [huffEq, huffAddX, huffAddY]
  field_simp [hDx, hDy]
  -- After clearing denominators the goal is the cleared identity.
  linear_combination hclear

/-- **T-8560 target theorem `ECDLP.R1029.H1`** (commutative-ring package):
identity, negation preservation, commutativity, and cleared-denominator curve
preservation over any `CommRing`. -/
theorem H1 {R : Type*} [CommRing R] (a b : R) :
    huffEq a b 0 0 ∧
    (∀ x y : R, huffEq a b x y → huffEq a b (-x) (-y)) ∧
    (∀ x1 y1 x2 y2 : R,
      huffNx x1 y1 x2 y2 = huffNx x2 y2 x1 y1 ∧
      huffDx x1 y1 x2 y2 = huffDx x2 y2 x1 y1 ∧
      huffNy x1 y1 x2 y2 = huffNy x2 y2 x1 y1 ∧
      huffDy x1 y1 x2 y2 = huffDy x2 y2 x1 y1) ∧
    (∀ x1 y1 x2 y2 : R, huffEq a b x1 y1 → huffEq a b x2 y2 →
      a * huffNx x1 y1 x2 y2 * huffDx x1 y1 x2 y2 *
          ((huffNy x1 y1 x2 y2) ^ 2 - (huffDy x1 y1 x2 y2) ^ 2) =
        b * huffNy x1 y1 x2 y2 * huffDy x1 y1 x2 y2 *
          ((huffNx x1 y1 x2 y2) ^ 2 - (huffDx x1 y1 x2 y2) ^ 2)) := by
  refine ⟨huff_identity a b, fun x y h => huff_neg a b x y h,
    huff_add_comm, fun x1 y1 x2 y2 h1 h2 =>
      huff_curve_cleared a b x1 y1 x2 y2 h1 h2⟩

/-- **T-8560 field package `ECDLP.R1029.H1_field`**: identity addition,
negation cancellation, and field-level curve preservation. -/
theorem H1_field {K : Type*} [Field K] (a b : K) :
    (∀ x y : K, huffAddX x y 0 0 = x ∧ huffAddY x y 0 0 = y) ∧
    (∀ x y : K, 1 - x ^ 2 ≠ 0 → 1 - y ^ 2 ≠ 0 →
      huffAddX x y (-x) (-y) = 0 ∧ huffAddY x y (-x) (-y) = 0) ∧
    (∀ x1 y1 x2 y2 : K, huffEq a b x1 y1 → huffEq a b x2 y2 →
      huffDx x1 y1 x2 y2 ≠ 0 → huffDy x1 y1 x2 y2 ≠ 0 →
      huffEq a b (huffAddX x1 y1 x2 y2) (huffAddY x1 y1 x2 y2)) := by
  refine ⟨fun x y => huff_add_zero x y,
    fun x y hx hy => huff_add_neg x y hx hy,
    fun x1 y1 x2 y2 h1 h2 hDx hDy =>
      huff_add_on_curve_field a b x1 y1 x2 y2 h1 h2 hDx hDy⟩

end ECDLP.R1029
