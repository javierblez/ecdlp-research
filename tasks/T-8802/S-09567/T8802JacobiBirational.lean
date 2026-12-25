import Mathlib.Tactic

/-!
# T-8802 (`ECDLP.R382.H3`): birational map from J_a to v^2 = (u+2a)(u^2-4)

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms
only, no `native_decide`, `#` commands, attributes, or custom syntax) in
namespace `ECDLP.R382`.

For the Jacobi quartic `J_a : y^2 = x^4 + 2*a*x^2 + 1` (d = 1), with
`U = 2*(y+1)` and `V = 4*(y+1+a*x^2)`:
- `V^2 = (U + 2*a*x^2)*(U^2 - 4*x^4)` identically on the curve;
- dividing by `x^6` gives `v^2 = (u+2a)(u^2-4)` for `u = U/x^2`,
  `v = V/x^3` over a field with `x != 0`;
- the monic cubic `f(u) = u^3 + 2*a*u^2 - 4*u - 8*a` has discriminant
  `256*(a^2-1)^2`, equal to the Vieta product of squared root differences.
-/

namespace ECDLP.R382

/-- Birational map first coordinate `U = 2*(y + 1)`. -/
def biratU {R : Type*} [CommRing R] (_x y : R) : R :=
  2 * (y + 1)

/-- Birational map second coordinate `V = 4*(y + 1 + a*x^2)`. -/
def biratV {R : Type*} [CommRing R] (a x y : R) : R :=
  4 * (y + 1 + a * x ^ 2)

/-- Cleared-denominator birational curve identity
`V^2 = (U + 2*a*x^2)*(U^2 - 4*x^4)` on `J_a`. -/
theorem birat_cleared_identity {R : Type*} [CommRing R] (a x y : R)
    (hcurve : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) :
    (biratV a x y) ^ 2 =
      (biratU x y + 2 * a * x ^ 2) *
        ((biratU x y) ^ 2 - 4 * x ^ 4) := by
  simp only [biratU, biratV]
  linear_combination (-8 * (a * x ^ 2 + y + 1)) * hcurve

/-- Affine cubic-form identity over a field with `x != 0`:
for `u = U/x^2` and `v = V/x^3`, `v^2 = (u+2a)*(u-2)*(u+2)`. -/
theorem birat_affine_cubic {F : Type*} [Field F] (a x y : F)
    (hcurve : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) (hx : x ≠ 0) :
    let U : F := biratU x y
    let V : F := biratV a x y
    let u : F := U / x ^ 2
    let v : F := V / x ^ 3
    v ^ 2 = (u + 2 * a) * (u - 2) * (u + 2) := by
  intro U V u v
  have h := birat_cleared_identity a x y hcurve
  have hx2 : x ^ 2 ≠ 0 := pow_ne_zero 2 hx
  have hx3 : x ^ 3 ≠ 0 := pow_ne_zero 3 hx
  have hx6 : x ^ 6 ≠ 0 := pow_ne_zero 6 hx
  dsimp only [u, v]
  field_simp [hx, hx2, hx3, hx6]
  dsimp only [U, V]
  -- clear denominators to the cleared identity
  have h' : (biratV a x y) ^ 2 =
      (biratU x y + 2 * a * x ^ 2) *
        ((biratU x y) ^ 2 - 4 * x ^ 4) := h
  ring_nf at h' ⊢
  -- Both sides are equal after multiplying by x^6, by h'.
  linear_combination h'

/-- Monic cubic `u^3 + 2*a*u^2 - 4*u - 8*a = (u+2a)(u-2)(u+2)`.-/
def cubicPoly {R : Type*} [CommRing R] (a u : R) : R :=
  u ^ 3 + 2 * a * u ^ 2 - 4 * u - 8 * a

/-- Standard discriminant `A^2 B^2 - 4B^3 - 4A^3 C - 27C^2 + 18ABC` of the
monic cubic `u^3 + A*u^2 + B*u + C`. -/
def cubicDisc {R : Type*} [CommRing R] (A B C : R) : R :=
  A ^ 2 * B ^ 2 - 4 * B ^ 3 - 4 * A ^ 3 * C - 27 * C ^ 2 +
    18 * A * B * C

/-- Vieta discriminant product `(r1-r2)^2*(r1-r3)^2*(r2-r3)^2`. -/
def vietaDisc {R : Type*} [CommRing R] (r1 r2 r3 : R) : R :=
  (r1 - r2) ^ 2 * (r1 - r3) ^ 2 * (r2 - r3) ^ 2

/-- The cubic `(u+2a)(u-2)(u+2)` expands to `cubicPoly a u`. -/
theorem cubicPoly_factor {R : Type*} [CommRing R] (a u : R) :
    cubicPoly a u = (u + 2 * a) * (u - 2) * (u + 2) := by
  simp only [cubicPoly]
  ring

/-- Cubic discriminant of `u^3 + 2a u^2 - 4u - 8a` is `256*(a^2-1)^2`. -/
theorem cubic_discriminant {R : Type*} [CommRing R] (a : R) :
    cubicDisc (2 * a) (-4) (-8 * a) = 256 * (a ^ 2 - 1) ^ 2 := by
  simp only [cubicDisc]
  ring

/-- The standard discriminant agrees with the Vieta root-difference product
on roots `-2a, 2, -2`. -/
theorem cubic_discriminant_vieta {R : Type*} [CommRing R] (a : R) :
    cubicDisc (2 * a) (-4) (-8 * a) =
        vietaDisc (-2 * a) 2 (-2) ∧
      vietaDisc (-2 * a) 2 (-2) = 256 * (a ^ 2 - 1) ^ 2 := by
  constructor
  · simp only [cubicDisc, vietaDisc]
    ring
  · simp only [vietaDisc]
    ring

/-- **T-8802 target theorem `ECDLP.R382.H3`**. -/
theorem H3 {R : Type*} [CommRing R] (a x y : R)
    (hcurve : y ^ 2 = x ^ 4 + 2 * a * x ^ 2 + 1) :
    (biratV a x y) ^ 2 =
        (biratU x y + 2 * a * x ^ 2) *
          ((biratU x y) ^ 2 - 4 * x ^ 4) ∧
      cubicDisc (2 * a) (-4) (-8 * a) = 256 * (a ^ 2 - 1) ^ 2 ∧
      vietaDisc (-2 * a) 2 (-2) = 256 * (a ^ 2 - 1) ^ 2 ∧
      cubicPoly a = fun u => (u + 2 * a) * (u - 2) * (u + 2) := by
  exact ⟨birat_cleared_identity a x y hcurve,
    cubic_discriminant a,
    (cubic_discriminant_vieta a).2,
    funext (cubicPoly_factor a)⟩

end ECDLP.R382
