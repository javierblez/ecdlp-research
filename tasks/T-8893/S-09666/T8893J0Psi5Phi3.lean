import Mathlib.Tactic

/-!
# T-8893 (`ECDLP.R415J0.H2`): x^3-collapsed closed forms of psi_5 and phi_3

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R415J0`.

Over any commutative ring `R`, with `f = x^3 + b`,
`f4 = x^6 + 20*b*x^3 - 8*b^2`, `psi3 = 3*x*(x^3 + 4*b)`, proves:
- `psi5 = 32*f^2*f4 - psi3^3 = 5*x^12 + 380*b*x^9 - 240*b^2*x^6 -
  1600*b^3*x^3 - 256*b^4`;
- `phi3 = x*psi3^2 - 8*f*f4 = x^9 - 96*b*x^6 + 48*b^2*x^3 + 64*b^3`;
- packaged target theorem `ECDLP.R415J0.H2`.
-/

namespace ECDLP.R415J0

/-- Division-polynomial cubic `f = x^3 + b`. -/
def j0_f {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 3 + b

/-- `f_4 = x^6 + 20b x^3 - 8b^2`. -/
def j0_f4 {R : Type*} [CommRing R] (b x : R) : R :=
  x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2

/-- `psi_3 = 3x(x^3 + 4b)`. -/
def j0_psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

/-- `psi_5 = 32 f^2 f_4 - psi_3^3`. -/
def j0_psi5 {R : Type*} [CommRing R] (b x : R) : R :=
  32 * (j0_f b x) ^ 2 * j0_f4 b x - (j0_psi3 b x) ^ 3

/-- `phi_3 = x psi_3^2 - 8 f f_4`. -/
def j0_phi3 {R : Type*} [CommRing R] (b x : R) : R :=
  x * (j0_psi3 b x) ^ 2 - 8 * j0_f b x * j0_f4 b x

/-- Closed x^3-collapsed form of `psi_5`. -/
theorem j0_psi5_closed {R : Type*} [CommRing R] (b x : R) :
    j0_psi5 b x =
      5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 -
        1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4 := by
  unfold j0_psi5 j0_f j0_f4 j0_psi3
  ring

/-- Closed x^3-collapsed form of `phi_3`. -/
theorem j0_phi3_closed {R : Type*} [CommRing R] (b x : R) :
    j0_phi3 b x =
      x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3 := by
  unfold j0_phi3 j0_f j0_f4 j0_psi3
  ring

/-- **T-8893 target theorem `ECDLP.R415J0.H2`**: packaged closed forms of
`psi_5` and `phi_3` over any commutative ring. -/
theorem H2 {R : Type*} [CommRing R] (b x : R) :
    (j0_psi5 b x =
        5 * x ^ 12 + 380 * b * x ^ 9 - 240 * b ^ 2 * x ^ 6 -
          1600 * b ^ 3 * x ^ 3 - 256 * b ^ 4) ∧
      (j0_phi3 b x =
        x ^ 9 - 96 * b * x ^ 6 + 48 * b ^ 2 * x ^ 3 + 64 * b ^ 3) :=
  ⟨j0_psi5_closed b x, j0_phi3_closed b x⟩

end ECDLP.R415J0
