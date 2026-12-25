import Mathlib.Tactic

/-!
# T-8813 (`ECDLP.R383.H1`): Montgomery <-> twisted Edwards birational map

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R383`.

Over any commutative ring `R`:
- `montEq A B x y : B*y^2 = x^3 + A*x^2 + x`;
- `edwEq A B u v : (A+2)*u^2 + B*v^2 = B + (A-2)*u^2*v^2`;
- the cleared forward map `(u,v) = (x/y, (x-1)/(x+1))` sends
  `montEq` to `edwEq` (zero-division polynomial identity);
- the cleared inverse map `(x,y) = ((1+v)/(1-v), (1+v)/((1-v)*u))`
  sends `edwEq` to `montEq` (zero-division polynomial identity);
- over a field, the rational maps preserve the curve equations and are
  two-sided inverses where denominators are nonzero;
- `H1` packages the two cleared CommRing directions.
-/

namespace ECDLP.R383

/-- Montgomery curve `B*y^2 = x^3 + A*x^2 + x`. -/
def montEq {R : Type*} [CommRing R] (A B x y : R) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

/-- Cleared-denominator twisted Edwards equation
`(A+2)*u^2 + B*v^2 = B + (A-2)*u^2*v^2`. -/
def edwEq {R : Type*} [CommRing R] (A B u v : R) : Prop :=
  (A + 2) * u ^ 2 + B * v ^ 2 = B + (A - 2) * u ^ 2 * v ^ 2

/-- Cleared forward identity obtained from `(u,v) = (x/y, (x-1)/(x+1))`
after multiplying by `y^2*(x+1)^2`. -/
def fwdCleared {R : Type*} [CommRing R] (A B x y : R) : Prop :=
  (A + 2) * x ^ 2 * (x + 1) ^ 2 + B * (x - 1) ^ 2 * y ^ 2 =
    B * y ^ 2 * (x + 1) ^ 2 + (A - 2) * x ^ 2 * (x - 1) ^ 2

/-- Cleared inverse identity obtained from
`(x,y) = ((1+v)/(1-v), (1+v)/((1-v)*u))` after multiplying by
`u^2*(1-v)^3`. -/
def invCleared {R : Type*} [CommRing R] (A B u v : R) : Prop :=
  B * (1 + v) ^ 2 * (1 - v) =
    u ^ 2 * (1 + v) ^ 3 +
      A * u ^ 2 * (1 + v) ^ 2 * (1 - v) +
      u ^ 2 * (1 + v) * (1 - v) ^ 2

/-- Forward cleared identity: a Montgomery point satisfies the cleared
twisted Edwards equation after substituting `u = x/y`, `v = (x-1)/(x+1)`. -/
theorem fwd_cleared {R : Type*} [CommRing R] (A B x y : R)
    (h : montEq A B x y) : fwdCleared A B x y := by
  unfold montEq at h
  unfold fwdCleared
  linear_combination (-4 * x) * h

/-- Inverse cleared identity: a twisted Edwards point satisfies the cleared
Montgomery equation after substituting `x = (1+v)/(1-v)`,
`y = (1+v)/((1-v)*u)`. -/
theorem inv_cleared {R : Type*} [CommRing R] (A B u v : R)
    (h : edwEq A B u v) : invCleared A B u v := by
  unfold edwEq at h
  unfold invCleared
  linear_combination (-(v + 1)) * h

/-- Rational forward map over a field: `(u,v) = (x/y, (x-1)/(x+1))`. -/
def toEdwards {F : Type*} [Field F] (x y : F) : F × F :=
  (x / y, (x - 1) / (x + 1))

/-- Rational inverse map over a field:
`(x,y) = ((1+v)/(1-v), (1+v)/((1-v)*u))`. -/
def toMont {F : Type*} [Field F] (u v : F) : F × F :=
  ((1 + v) / (1 - v), (1 + v) / ((1 - v) * u))

/-- The rational forward map preserves the curve equation over a field
when `y != 0` and `x + 1 != 0`. -/
theorem toEdwards_preserves {F : Type*} [Field F] (A B x y : F)
    (h : montEq A B x y) (hy : y ≠ 0) (hx1 : x + 1 ≠ 0) :
    edwEq A B (toEdwards x y).1 (toEdwards x y).2 := by
  unfold montEq at h
  unfold edwEq toEdwards
  field_simp [hy, hx1]
  linear_combination (-4 * x) * h

/-- The rational inverse map preserves the curve equation over a field
when `u != 0` and `1 - v != 0`. -/
theorem toMont_preserves {F : Type*} [Field F] (A B u v : F)
    (h : edwEq A B u v) (hu : u ≠ 0) (hv : 1 - v ≠ 0) :
    montEq A B (toMont u v).1 (toMont u v).2 := by
  unfold edwEq at h
  unfold montEq toMont
  field_simp [hu, hv]
  linear_combination (-(v + 1)) * h

/-- Forward then inverse recovers `(x,y)` (nonzero denominators, char != 2). -/
theorem toMont_toEdwards {F : Type*} [Field F] (x y : F)
    (h2 : (2 : F) ≠ 0) (hx0 : x ≠ 0) (hy0 : y ≠ 0)
    (hx1 : x + 1 ≠ 0) :
    toMont (toEdwards x y).1 (toEdwards x y).2 = (x, y) := by
  unfold toEdwards toMont
  have hxsub : x + 1 - (x - 1) ≠ 0 := by
    have h : x + 1 - (x - 1) = (2 : F) := by ring
    rw [h]
    exact h2
  have hsum : x + 1 + (x - 1) ≠ 0 := by
    intro hz
    have h : x + 1 + (x - 1) = 2 * x := by ring
    rw [h] at hz
    exact mul_ne_zero h2 hx0 hz
  refine Prod.ext ?_ ?_
  · field_simp [hy0, hx1, hxsub]
    ring
  · field_simp [hy0, hx1, hxsub, hsum]
    ring

/-- Inverse then forward recovers `(u,v)` (nonzero denominators, char != 2). -/
theorem toEdwards_toMont {F : Type*} [Field F] (u v : F)
    (h2 : (2 : F) ≠ 0) (hu : u ≠ 0) (hv1 : 1 - v ≠ 0)
    (hv0 : 1 + v ≠ 0) :
    toEdwards (toMont u v).1 (toMont u v).2 = (u, v) := by
  unfold toEdwards toMont
  have hsum : 1 + v + (1 - v) ≠ 0 := by
    have h : 1 + v + (1 - v) = (2 : F) := by ring
    rw [h]
    exact h2
  refine Prod.ext ?_ ?_
  · field_simp [hu, hv1, hv0, hsum]
  · field_simp [hu, hv1, hv0, hsum, h2]
    ring

/-- **T-8813 target theorem `ECDLP.R383.H1`**: both cleared-denominator
directions of the Montgomery <-> twisted Edwards birational map over any
commutative ring. -/
theorem H1 {R : Type*} [CommRing R] (A B x y u v : R)
    (hM : montEq A B x y) (hE : edwEq A B u v) :
    fwdCleared A B x y ∧ invCleared A B u v :=
  ⟨fwd_cleared A B x y hM, inv_cleared A B u v hE⟩

end ECDLP.R383
