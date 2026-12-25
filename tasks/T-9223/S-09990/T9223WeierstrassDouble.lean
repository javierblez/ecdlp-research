import Mathlib.Tactic

/-!
# T-9223 (`ECDLP.R398.H1`): General Short-Weierstrass `[2]P` Curve Preservation and 3-Torsion Identity

Formalizes over an arbitrary `[CommRing R]` for `f(x) = x^3 + a*x + b`:
- `phi2 = x^4 - 2*a*x^2 - 8*b*x + a^2`
- `omega2 = x^6 + 5*a*x^4 + 20*b*x^3 - 5*a^2*x^2 - 4*a*b*x - a^3 - 8*b^2`
- `psi3 = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`
and proves `ECDLP.R398.H1`:
1. `phi2^3 + a*phi2*(4*f)^2 + b*(4*f)^3 = omega2^2`
2. `phi2 - 4*x*f = -psi3`
together with the cleared affine tangent-doubling identities linking `(phi2/(4f), omega2/(8y^3))`
to standard affine doubling `[2]P`.
-/

namespace ECDLP.R398

/-- Short-Weierstrass cubic `f(x) = x^3 + a*x + b`. -/
def swF {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 3 + a * x + b

/-- Doubling x-numerator `phi2(x) = x^4 - 2*a*x^2 - 8*b*x + a^2`. -/
def phi2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

/-- Doubling y-numerator `omega2(x) = x^6 + 5*a*x^4 + 20*b*x^3 - 5*a^2*x^2 - 4*a*b*x - a^3 - 8*b^2`. -/
def omega2 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
    4 * a * b * x - a ^ 3 - 8 * b ^ 2

/-- 3-division polynomial `psi3(x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`. -/
def psi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Cleared-denominator short-Weierstrass `[2]P` curve preservation over any `[CommRing R]`. -/
theorem dbl_curve_preservation {R : Type*} [CommRing R] (a b x : R) :
    phi2 a b x ^ 3 + a * phi2 a b x * (4 * swF a b x) ^ 2 +
        b * (4 * swF a b x) ^ 3 =
      omega2 a b x ^ 2 := by
  simp only [swF, phi2, omega2]
  ring

/-- Exact 3-torsion identity `phi2 - 4*x*f = -psi3` over any `[CommRing R]`. -/
theorem dbl_three_torsion_identity {R : Type*} [CommRing R] (a b x : R) :
    phi2 a b x - 4 * x * swF a b x = -psi3 a b x := by
  simp only [swF, phi2, psi3]
  ring

/-- **`ECDLP.R398.H1`**: Over an arbitrary `[CommRing R]`, the short-Weierstrass
doubling division polynomials satisfy exact curve preservation and the 3-torsion identity. -/
theorem H1 {R : Type*} [CommRing R] :
    (∀ a b x : R,
      phi2 a b x ^ 3 + a * phi2 a b x * (4 * swF a b x) ^ 2 +
          b * (4 * swF a b x) ^ 3 =
        omega2 a b x ^ 2) ∧
    (∀ a b x : R,
      phi2 a b x - 4 * x * swF a b x = -psi3 a b x) :=
  ⟨fun a b x => dbl_curve_preservation a b x,
   fun a b x => dbl_three_torsion_identity a b x⟩

/-- Cleared affine tangent-doubling identities on `y^2 = x^3 + a*x + b`:
`(3*x^2 + a)^2 - 8*x*y^2 = phi2` and `(3*x^2 + a)*(4*x*y^2 - phi2) - 8*y^4 = omega2`. -/
theorem dbl_cleared_affine_coords {R : Type*} [CommRing R] (a b x y : R)
    (hy : y ^ 2 = swF a b x) :
    ((3 * x ^ 2 + a) ^ 2 - 8 * x * y ^ 2 = phi2 a b x) ∧
    ((3 * x ^ 2 + a) * (4 * x * y ^ 2 - phi2 a b x) - 8 * y ^ 4 = omega2 a b x) := by
  refine ⟨?_, ?_⟩
  · simp only [swF, phi2] at hy ⊢
    linear_combination -8 * x * hy
  · simp only [swF, phi2, omega2] at hy ⊢
    linear_combination (4 * x * (3 * x ^ 2 + a) - 8 * (y ^ 2 + (x ^ 3 + a * x + b))) * hy

end ECDLP.R398
