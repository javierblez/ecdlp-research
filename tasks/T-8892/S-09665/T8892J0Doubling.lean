import Mathlib.Tactic

/-!
# T-8892 (`ECDLP.R415J0.H1`): j = 0 doubling and 3- and 4-torsion identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R415J0`.

Over any commutative ring `R`, with `f = x^3 + b`,
`phi2 = x*(x^3 - 8*b)`, `f4 = x^6 + 20*b*x^3 - 8*b^2`, and
`psi3 = 3*x*(x^3 + 4*b)`, proves:
- `phi2^3 + b*(4*f)^3 = f4^2` (doubling curve preservation);
- `phi2 - 4*x*f = -psi3` (3-torsion relation);
- packaged target theorem `ECDLP.R415J0.H1`.
-/

namespace ECDLP.R415J0

/-- Division-polynomial cubic `f = x^3 + b`. -/
def j0_f {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 3 + b

/-- Doubling numerator `phi_2 = x*(x^3 - 8b)`. -/
def j0_phi2 {R : Type*} [CommRing R] (b x : R) : R :=
  x * (x ^ 3 - 8 * b)

/-- Doubling denominator factor `f_4 = x^6 + 20b x^3 - 8b^2`. -/
def j0_f4 {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

/-- 3-division polynomial `psi_3 = 3x(x^3 + 4b)` on `y^2 = x^3 + b`. -/
def j0_psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- Exact j = 0 doubling curve-preservation identity:
`phi_2^3 + b*(4*f)^3 = f_4^2`. -/
theorem j0_doubling_curve_pres {R : Type*} [CommRing R] (b x : R) :
    (j0_phi2 b x) ^ 3 + b * (4 * j0_f b x) ^ 3 = (j0_f4 b x) ^ 2 := by
  unfold j0_phi2 j0_f j0_f4
  ring

/-- Exact 3-torsion relation `phi_2 - 4*x*f = -psi_3(x)`. -/
theorem j0_three_torsion_relation {R : Type*} [CommRing R] (b x : R) :
    j0_phi2 b x - 4 * x * j0_f b x = -j0_psi3 b x := by
  unfold j0_phi2 j0_f j0_psi3
  ring

/-- **T-8892 target theorem `ECDLP.R415J0.H1`**: packaged doubling
curve-preservation and 3-torsion identities over any commutative ring. -/
theorem H1 {R : Type*} [CommRing R] (b x : R) :
    (j0_phi2 b x) ^ 3 + b * (4 * j0_f b x) ^ 3 = (j0_f4 b x) ^ 2 ∧
      j0_phi2 b x - 4 * x * j0_f b x = -j0_psi3 b x :=
  ⟨j0_doubling_curve_pres b x, j0_three_torsion_relation b x⟩

end ECDLP.R415J0
