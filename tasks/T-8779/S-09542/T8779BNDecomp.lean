import Mathlib.Tactic

/-!
# T-8779 (`ECDLP.R412J0.H1`): BN hard-part base-p decomposition

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R412J0`.
-/

namespace ECDLP.R412J0

/-- BN curve characteristic parameter `p(u)`. -/
def bnP {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 24 * u ^ 2 + 6 * u + 1

/-- BN subgroup order parameter `r(u)`. -/
def bnR {R : Type*} [CommRing R] (u : R) : R :=
  36 * u ^ 4 + 36 * u ^ 3 + 18 * u ^ 2 + 6 * u + 1

/-- BN base-p decomposition coefficient `lambda_2`. -/
def bnLam2 {R : Type*} [CommRing R] (u : R) : R := 6 * u ^ 2 + 1

/-- BN base-p decomposition coefficient `lambda_1`. -/
def bnLam1 {R : Type*} [CommRing R] (u : R) : R :=
  -36 * u ^ 3 - 18 * u ^ 2 - 12 * u + 1

/-- BN base-p decomposition coefficient `lambda_0`. -/
def bnLam0 {R : Type*} [CommRing R] (u : R) : R :=
  -36 * u ^ 3 - 30 * u ^ 2 - 18 * u - 2

/-- Exact BN hard-part decomposition over any commutative ring:
`p^4 - p^2 + 1 = r (lambda_0 + lambda_1 p + lambda_2 p^2 + p^3)`. -/
theorem bn_hard_part_decomposition {R : Type*} [CommRing R] (u : R) :
    (bnP u) ^ 4 - (bnP u) ^ 2 + 1 =
      bnR u * (bnLam0 u + bnLam1 u * bnP u +
        bnLam2 u * (bnP u) ^ 2 + (bnP u) ^ 3) := by
  unfold bnP bnR bnLam0 bnLam1 bnLam2
  ring

/-- **T-8779 target theorem `ECDLP.R412J0.H1`**. -/
theorem H1 {R : Type*} [CommRing R] (u : R) :
    (bnP u) ^ 4 - (bnP u) ^ 2 + 1 =
      bnR u * (bnLam0 u + bnLam1 u * bnP u +
        bnLam2 u * (bnP u) ^ 2 + (bnP u) ^ 3) :=
  bn_hard_part_decomposition u

end ECDLP.R412J0
