import Mathlib.Tactic

/-!
# T-8815 (`ECDLP.R383.H3`): Montgomery 2-torsion `(0, 0)` and 4-torsion at `x = ±1`

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R383`.

Over any commutative ring `R`, for the Montgomery curve
`M_{A,B} : B * y^2 = x^3 + A * x^2 + x`, proves:
1. `(0, 0)` always lies on `M_{A,B}` (exact 2-torsion point with `y = 0`).
2. The `xDBL` numerator `(x^2 - 1)^2` vanishes at `x = 1` and `x = -1`.
3. The curve RHS `x^3 + A * x^2 + x` evaluates to `A + 2` at `x = 1` and
   `A - 2` at `x = -1` (so `(±1, y)` lies on `M_{A,B}` iff `B * y^2 = A ± 2`).
4. For any `(x, y)` on `M_{A,B}`, `4 * B * y^2 = 4 * x * (x^2 + A * x + 1)`
   (the exact `xDBL` denominator).
5. Target theorem `ECDLP.R383.H3` packaging all four core identities.
6. Cleared-denominator affine doubling x-numerator identity
   `B * (3 * x^2 + 2 * A * x + 1)^2 - (A + 2 * x) * (2 * B * y)^2 = B * (x^2 - 1)^2`,
   plus the 2-torsion factorization `x^3 + A * x^2 + x = x * (x^2 + A * x + 1)`
   and discriminant identity `A^2 - 4 = (A - 2) * (A + 2)`.
-/

namespace ECDLP.R383

/-- Montgomery curve RHS `f_A(x) = x^3 + A * x^2 + x`. -/
def montRhs {R : Type*} [CommRing R] (A x : R) : R :=
  x ^ 3 + A * x ^ 2 + x

/-- Montgomery curve equation `B * y^2 = x^3 + A * x^2 + x`. -/
def montCurve {R : Type*} [CommRing R] (A B x y : R) : Prop :=
  B * y ^ 2 = montRhs A x

/-- Montgomery `xDBL` x-numerator `(x^2 - 1)^2`. -/
def xDblNum {R : Type*} [CommRing R] (x : R) : R :=
  (x ^ 2 - 1) ^ 2

/-- Montgomery `xDBL` denominator `4 * x * (x^2 + A * x + 1)`. -/
def xDblDen {R : Type*} [CommRing R] (A x : R) : R :=
  4 * x * (x ^ 2 + A * x + 1)

/-- The origin `(0, 0)` lies on every Montgomery curve `B * y^2 = x^3 + A * x^2 + x`. -/
theorem origin_on_mont {R : Type*} [CommRing R] (A B : R) :
    montCurve A B 0 0 := by
  unfold montCurve montRhs
  ring

/-- The `xDBL` numerator `(x^2 - 1)^2` vanishes at `x = 1` and `x = -1`. -/
theorem xdbl_num_at_pm1 {R : Type*} [CommRing R] :
    xDblNum (1 : R) = 0 ∧ xDblNum (-1 : R) = 0 := by
  unfold xDblNum
  exact ⟨by ring, by ring⟩

/-- The curve RHS evaluates to `A + 2` at `x = 1` and `A - 2` at `x = -1`. -/
theorem mont_rhs_at_pm1 {R : Type*} [CommRing R] (A : R) :
    montRhs A 1 = A + 2 ∧ montRhs A (-1) = A - 2 := by
  unfold montRhs
  exact ⟨by ring, by ring⟩

/-- On any Montgomery curve `B * y^2 = x^3 + A * x^2 + x`,
`4 * B * y^2 = 4 * x * (x^2 + A * x + 1)` (the `xDBL` denominator). -/
theorem xdbl_den_eq_4By2 {R : Type*} [CommRing R] (A B x y : R)
    (h : montCurve A B x y) :
    4 * B * y ^ 2 = xDblDen A x := by
  unfold montCurve montRhs at h
  unfold xDblDen
  linear_combination 4 * h

/-- Cleared-denominator affine doubling x-numerator identity on `M_{A,B}`:
`B * (3 * x^2 + 2 * A * x + 1)^2 - (A + 2 * x) * (2 * B * y)^2 = B * (x^2 - 1)^2`. -/
theorem mont_dbl_x_num_cleared {R : Type*} [CommRing R] (A B x y : R)
    (h : montCurve A B x y) :
    B * (3 * x ^ 2 + 2 * A * x + 1) ^ 2 - (A + 2 * x) * (2 * B * y) ^ 2 =
      B * xDblNum x := by
  unfold montCurve montRhs at h
  unfold xDblNum
  linear_combination -4 * B * (A + 2 * x) * h

/-- Factorization of the Montgomery cubic and 2-torsion discriminant
`A^2 - 4 = (A - 2) * (A + 2)`. -/
theorem mont_2torsion_factor_and_disc {R : Type*} [CommRing R] (A x : R) :
    montRhs A x = x * (x ^ 2 + A * x + 1) ∧
      A ^ 2 - 4 = (A - 2) * (A + 2) := by
  unfold montRhs
  exact ⟨by ring, by ring⟩

/-- **T-8815 target theorem `ECDLP.R383.H3`**:
Over any commutative ring `R`, for `(x, y)` on `B * y^2 = x^3 + A * x^2 + x`:
1. `(0, 0)` lies on the curve;
2. `(1^2 - 1)^2 = 0` and `((-1)^2 - 1)^2 = 0`;
3. `montRhs A 1 = A + 2` and `montRhs A (-1) = A - 2`;
4. `4 * B * y^2 = 4 * x * (x^2 + A * x + 1)`. -/
theorem H3 {R : Type*} [CommRing R] (A B x y : R)
    (h : montCurve A B x y) :
    montCurve A B 0 0 ∧
      xDblNum (1 : R) = 0 ∧
      xDblNum (-1 : R) = 0 ∧
      montRhs A 1 = A + 2 ∧
      montRhs A (-1) = A - 2 ∧
      4 * B * y ^ 2 = xDblDen A x :=
  ⟨origin_on_mont A B,
    (xdbl_num_at_pm1 (R := R)).1,
    (xdbl_num_at_pm1 (R := R)).2,
    (mont_rhs_at_pm1 A).1,
    (mont_rhs_at_pm1 A).2,
    xdbl_den_eq_4By2 A B x y h⟩

end ECDLP.R383
