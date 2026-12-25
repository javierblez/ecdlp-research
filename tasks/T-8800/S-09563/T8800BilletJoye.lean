import Mathlib.Tactic

/-!
# T-8800 (`ECDLP.R382.H1`): Billet-Joye unified addition preservation & commutativity

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R382`.

Over any commutative ring `R`, for points `(x1, y1), (x2, y2)` on the Jacobi
quartic `y^2 = x^4 + 2 * a * x^2 + 1`, defines the cleared-denominator
Billet-Joye unified addition outputs:
- `bjX3 = x1 * y2 + y1 * x2`
- `bjD  = 1 - x1^2 * x2^2`
- `bjY3 = (1 + x1^2 * x2^2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1^2 + x2^2)`

and proves:
1. Cleared-denominator curve preservation: `bjY3^2 = bjX3^4 + 2 * a * bjX3^2 * bjD^2 + bjD^4`.
2. Exact commutativity of `(bjX3, bjY3, bjD)` under `(x1, y1) <-> (x2, y2)`.
3. Target theorem `ECDLP.R382.H1` packaging preservation and commutativity.
4. Neutral element `(0, 1)`, negation `(-x, y)` with `bjX3 = 0` and `bjY3 = bjD^2`,
   and unified doubling specialization `(x2, y2) = (x1, y1)`.
-/

namespace ECDLP.R382

/-- Affine Jacobi quartic equation `y^2 = x^4 + 2 * a * x^2 + 1`. -/
def jacobiCurve {R : Type*} [CommRing R] (a x y : R) : Prop :=
  y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1

/-- Weighted projective Jacobi quartic equation
`Y^2 = X^4 + 2 * a * X^2 * D^2 + D^4`. -/
def jacobiProj {R : Type*} [CommRing R] (a X Y D : R) : Prop :=
  Y ^ 2 = X ^ 4 + 2 * a * X ^ 2 * D ^ 2 + D ^ 4

/-- Cleared-denominator Billet-Joye sum x-numerator `X3 = x1 * y2 + y1 * x2`. -/
def bjX3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) : R :=
  x1 * y2 + y1 * x2

/-- Cleared-denominator Billet-Joye denominator `D = 1 - x1^2 * x2^2`. -/
def bjD {R : Type*} [CommRing R] (x1 x2 : R) : R :=
  1 - x1 ^ 2 * x2 ^ 2

/-- Cleared-denominator Billet-Joye sum y-numerator
`Y3 = (1 + x1^2 * x2^2) * (y1 * y2 + 2 * a * x1 * x2) + 2 * x1 * x2 * (x1^2 + x2^2)`. -/
def bjY3 {R : Type*} [CommRing R] (a x1 y1 x2 y2 : R) : R :=
  (1 + x1 ^ 2 * x2 ^ 2) * (y1 * y2 + 2 * a * x1 * x2) +
    2 * x1 * x2 * (x1 ^ 2 + x2 ^ 2)

/-- Swapping `(x1, y1) <-> (x2, y2)` leaves `bjX3` invariant. -/
theorem bj_comm_X3 {R : Type*} [CommRing R] (x1 y1 x2 y2 : R) :
    bjX3 x2 y2 x1 y1 = bjX3 x1 y1 x2 y2 := by
  unfold bjX3
  ring

/-- Swapping `(x1, y1) <-> (x2, y2)` leaves `bjD` invariant. -/
theorem bj_comm_D {R : Type*} [CommRing R] (x1 x2 : R) :
    bjD x2 x1 = bjD x1 x2 := by
  unfold bjD
  ring

/-- Swapping `(x1, y1) <-> (x2, y2)` leaves `bjY3` invariant. -/
theorem bj_comm_Y3 {R : Type*} [CommRing R] (a x1 y1 x2 y2 : R) :
    bjY3 a x2 y2 x1 y1 = bjY3 a x1 y1 x2 y2 := by
  unfold bjY3
  ring

/-- Cleared-denominator Billet-Joye unified addition preserves the Jacobi quartic
`Y3^2 = X3^4 + 2 * a * X3^2 * D^2 + D^4` over any commutative ring `R`. -/
theorem bj_preservation {R : Type*} [CommRing R]
    (a x1 y1 x2 y2 : R)
    (h1 : jacobiCurve a x1 y1)
    (h2 : jacobiCurve a x2 y2) :
    jacobiProj a (bjX3 x1 y1 x2 y2) (bjY3 a x1 y1 x2 y2) (bjD x1 x2) := by
  unfold jacobiCurve at h1 h2
  unfold jacobiProj bjX3 bjY3 bjD
  linear_combination
    (y2 ^ 2 - x2 ^ 4 - y1 ^ 2 * x2 ^ 4 - 4 * x1 * y1 * x2 ^ 3 * y2 -
      4 * x1 ^ 2 * x2 ^ 2 * y2 ^ 2 - x1 ^ 4 * x2 ^ 4 +
      x1 ^ 4 * x2 ^ 4 * y2 ^ 2 - 2 * a * x2 ^ 2 +
      2 * a * x1 ^ 2 * x2 ^ 4 - 2 * a * x1 ^ 4 * x2 ^ 6) * h1 +
    (1 - 4 * x1 ^ 2 * x2 ^ 2 - 4 * x1 ^ 3 * y1 * x2 * y2 -
      x1 ^ 4 * y2 ^ 2 - 4 * x1 ^ 6 * x2 ^ 2 +
      x1 ^ 8 * x2 ^ 4 - 6 * a * x1 ^ 4 * x2 ^ 2) * h2

/-- **T-8800 target theorem `ECDLP.R382.H1`**:
Over any commutative ring `R`, for points `(x1, y1)` and `(x2, y2)` on
`y^2 = x^4 + 2 * a * x^2 + 1`, the cleared-denominator Billet-Joye sum
`(X3, Y3, D)` satisfies `Y3^2 = X3^4 + 2 * a * X3^2 * D^2 + D^4` and is
symmetric under `(x1, y1) <-> (x2, y2)`. -/
theorem H1 {R : Type*} [CommRing R]
    (a x1 y1 x2 y2 : R)
    (h1 : jacobiCurve a x1 y1)
    (h2 : jacobiCurve a x2 y2) :
    jacobiProj a (bjX3 x1 y1 x2 y2) (bjY3 a x1 y1 x2 y2) (bjD x1 x2) ∧
      bjX3 x2 y2 x1 y1 = bjX3 x1 y1 x2 y2 ∧
      bjY3 a x2 y2 x1 y1 = bjY3 a x1 y1 x2 y2 ∧
      bjD x2 x1 = bjD x1 x2 :=
  ⟨bj_preservation a x1 y1 x2 y2 h1 h2,
    bj_comm_X3 x1 y1 x2 y2,
    bj_comm_Y3 a x1 y1 x2 y2,
    bj_comm_D x1 x2⟩

/-- Neutral element `(0, 1)` lies on the Jacobi quartic and acts identically on the right. -/
theorem bj_neutral_right {R : Type*} [CommRing R] (a x y : R) :
    jacobiCurve a 0 1 ∧
      bjX3 x y 0 1 = x ∧
      bjY3 a x y 0 1 = y ∧
      bjD x 0 = 1 := by
  unfold jacobiCurve bjX3 bjY3 bjD
  refine ⟨by ring, by ring, by ring, by ring⟩

/-- Negation `(-x, y)` lies on `J_a`, and adding `(x, y)` to `(-x, y)` yields
`X3 = 0` and `Y3 = D^2` (normalizing to `(0, 1)` whenever `D` is a unit). -/
theorem bj_inverse {R : Type*} [CommRing R] (a x y : R)
    (h : jacobiCurve a x y) :
    jacobiCurve a (-x) y ∧
      bjX3 x y (-x) y = 0 ∧
      bjY3 a x y (-x) y = (bjD x (-x)) ^ 2 := by
  unfold jacobiCurve at h ⊢
  unfold bjX3 bjY3 bjD
  refine ⟨by linear_combination h, by ring, by linear_combination (1 + x ^ 4) * h⟩

/-- Unified doubling specialization `(x2, y2) = (x1, y1)` yields exact curve
preservation with `X3 = 2 * x * y` and `D = 1 - x^4`. -/
theorem bj_unified_doubling {R : Type*} [CommRing R] (a x y : R)
    (h : jacobiCurve a x y) :
    bjX3 x y x y = 2 * x * y ∧
      bjD x x = 1 - x ^ 4 ∧
      jacobiProj a (bjX3 x y x y) (bjY3 a x y x y) (bjD x x) :=
  ⟨by unfold bjX3; ring, by unfold bjD; ring, bj_preservation a x y x y h h⟩

end ECDLP.R382
