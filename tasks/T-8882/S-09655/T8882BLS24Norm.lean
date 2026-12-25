import Mathlib.Tactic

/-!
# T-8882 (`ECDLP.R414J0.H3`): BLS24 D = -3 CM norm and G1 cofactor identities

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R414J0`.

Over any commutative ring `R`, with `bls24_r u = u^8 - u^4 + 1`,
`bls24_t u = u + 1`, `bls24_p3 u = (u - 1)^2 * bls24_r u + 3*u`
(representing `3*p(u)`), and `bls24_y u = (u - 1)*(2*u^4 - 1)`:
1. scaled `D = -3` CM norm:
   `4 * bls24_p3 u - 3 * (bls24_t u)^2 = (bls24_y u)^2`;
2. G1 cofactor identity under `hp : 3*p = bls24_p3 u`:
   `3 * (p + 1 - bls24_t u) = (u - 1)^2 * bls24_r u`;
3. Frobenius-shift identity under `hp`:
   `3 * (p - u) = (u - 1)^2 * bls24_r u`;
4. packaged target theorem `ECDLP.R414J0.H3`.
-/

namespace ECDLP.R414J0

/-- BLS24 subgroup-order polynomial `r(u) = u^8 - u^4 + 1`. -/
def bls24_r {R : Type*} [CommRing R] (u : R) : R :=
  u ^ 8 - u ^ 4 + 1

/-- BLS24 Frobenius trace `t(u) = u + 1`. -/
def bls24_t {R : Type*} [CommRing R] (u : R) : R :=
  u + 1

/-- Triple of BLS24 base-field polynomial:
`bls24_p3 u = (u - 1)^2 * r(u) + 3*u = 3*p(u)`. -/
def bls24_p3 {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) ^ 2 * bls24_r u + 3 * u

/-- CM norm square factor `y(u) = (u - 1) * (2*u^4 - 1)`. -/
def bls24_y {R : Type*} [CommRing R] (u : R) : R :=
  (u - 1) * (2 * u ^ 4 - 1)

/-- Scaled `D = -3` CM norm identity directly in `u`. -/
theorem cm_norm_scaled {R : Type*} [CommRing R] (u : R) :
    4 * bls24_p3 u - 3 * (bls24_t u) ^ 2 = (bls24_y u) ^ 2 := by
  unfold bls24_p3 bls24_t bls24_y bls24_r
  ring

/-- Scaled `D = -3` CM norm identity in terms of `p` under
`hp : 3*p = bls24_p3 u`. -/
theorem cm_norm {R : Type*} [CommRing R] (p u : R)
    (hp : 3 * p = bls24_p3 u) :
    4 * (3 * p) - 3 * (bls24_t u) ^ 2 = (bls24_y u) ^ 2 := by
  rw [hp]
  exact cm_norm_scaled u

/-- `G1` group-order cofactor identity over any commutative ring. -/
theorem g1_cofactor {R : Type*} [CommRing R] (p u : R)
    (hp : 3 * p = bls24_p3 u) :
    3 * (p + 1 - bls24_t u) =
      (u - 1) ^ 2 * bls24_r u := by
  unfold bls24_p3 bls24_r at hp
  unfold bls24_t bls24_r
  linear_combination hp

/-- Frobenius-shift identity over any commutative ring. -/
theorem frobenius_shift {R : Type*} [CommRing R] (p u : R)
    (hp : 3 * p = bls24_p3 u) :
    3 * (p - u) = (u - 1) ^ 2 * bls24_r u := by
  unfold bls24_p3 bls24_r at hp
  unfold bls24_r
  linear_combination hp

/-- **T-8882 target theorem `ECDLP.R414J0.H3`**: packaged scaled CM norm,
G1 cofactor, and Frobenius-shift identities over any commutative ring. -/
theorem H3 {R : Type*} [CommRing R] (p u : R)
    (hp : 3 * p = bls24_p3 u) :
    (4 * (3 * p) - 3 * (bls24_t u) ^ 2 =
        ((u - 1) * (2 * u ^ 4 - 1)) ^ 2) ∧
      (3 * (p + 1 - bls24_t u) =
        (u - 1) ^ 2 * bls24_r u) ∧
      (3 * (p - u) = (u - 1) ^ 2 * bls24_r u) :=
  ⟨cm_norm p u hp, g1_cofactor p u hp, frobenius_shift p u hp⟩

end ECDLP.R414J0
