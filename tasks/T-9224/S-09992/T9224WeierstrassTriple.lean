import Mathlib.Tactic

/-!
# T-9224 (`ECDLP.R398.H2`): General `[3]P` Degree-27 Curve Preservation and 5-Torsion Identity

Formalizes over an arbitrary `[CommRing R]` for `f(x) = x^3 + a*x + b`:
- `phi2 = x^4 - 2*a*x^2 - 8*b*x + a^2`
- `omega2 = x^6 + 5*a*x^4 + 20*b*x^3 - 5*a^2*x^2 - 4*a*b*x - a^3 - 8*b^2`
- `psi3 = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`
- `phi3 = x * psi3^2 - 8 * f * omega2`
- `psi5 = 32 * f^2 * omega2 - psi3^3`
and proves `ECDLP.R398.H2`:
1. `phi2 * psi3^2 - 4 * f * phi3 = psi5` (proving `[3]P = -[2]P ↔ psi5(x) = 0`);
2. `phi3^3 + a * phi3 * psi3^4 + b * psi3^6 = f * (psi5 - 4 * omega2^2)^2`
   (degree-27 elliptic tripling curve preservation), proved structurally via the lower-degree
   doubling identities without degree-27 brute-force expansion.
-/

namespace ECDLP.R398

/-- Short-Weierstrass cubic `f(x) = x^3 + a*x + b`. -/
def swF3 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 3 + a * x + b

/-- Doubling x-numerator `phi2(x) = x^4 - 2*a*x^2 - 8*b*x + a^2`. -/
def phi2_3 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 4 - 2 * a * x ^ 2 - 8 * b * x + a ^ 2

/-- Doubling y-numerator `omega2(x)`. -/
def omega2_3 {R : Type*} [CommRing R] (a b x : R) : R :=
  x ^ 6 + 5 * a * x ^ 4 + 20 * b * x ^ 3 - 5 * a ^ 2 * x ^ 2 -
    4 * a * b * x - a ^ 3 - 8 * b ^ 2

/-- 3-division polynomial `psi3(x) = 3*x^4 + 6*a*x^2 + 12*b*x - a^2`. -/
def psi3_3 {R : Type*} [CommRing R] (a b x : R) : R :=
  3 * x ^ 4 + 6 * a * x ^ 2 + 12 * b * x - a ^ 2

/-- Tripling x-numerator `phi3(x) = x * psi3^2 - 8 * f * omega2`. -/
def phi3 {R : Type*} [CommRing R] (a b x : R) : R :=
  x * psi3_3 a b x ^ 2 - 8 * swF3 a b x * omega2_3 a b x

/-- 5-division polynomial `psi5(x) = 32 * f^2 * omega2 - psi3^3`. -/
def psi5 {R : Type*} [CommRing R] (a b x : R) : R :=
  32 * swF3 a b x ^ 2 * omega2_3 a b x - psi3_3 a b x ^ 3

/-- Exact 5-torsion identity `phi2 * psi3^2 - 4 * f * phi3 = psi5` over any `[CommRing R]`. -/
theorem triple_five_torsion_identity {R : Type*} [CommRing R] (a b x : R) :
    phi2_3 a b x * psi3_3 a b x ^ 2 - 4 * swF3 a b x * phi3 a b x =
      psi5 a b x := by
  have h3 : phi2_3 a b x - 4 * x * swF3 a b x = -psi3_3 a b x := by
    simp only [swF3, phi2_3, psi3_3]
    ring
  simp only [phi3, psi5]
  linear_combination psi3_3 a b x ^ 2 * h3

/-- Exact degree-27 elliptic tripling curve-preservation identity over any `[CommRing R]`:
`phi3^3 + a * phi3 * psi3^4 + b * psi3^6 = f * (psi5 - 4 * omega2^2)^2`. -/
theorem triple_curve_preservation {R : Type*} [CommRing R] (a b x : R) :
    phi3 a b x ^ 3 + a * phi3 a b x * psi3_3 a b x ^ 4 +
        b * psi3_3 a b x ^ 6 =
      swF3 a b x * (psi5 a b x - 4 * omega2_3 a b x ^ 2) ^ 2 := by
  have hf : x ^ 3 + a * x + b = swF3 a b x := rfl
  have hom : (3 * x ^ 2 + a) * psi3_3 a b x - 8 * swF3 a b x ^ 2 = omega2_3 a b x := by
    simp only [swF3, psi3_3, omega2_3]
    ring
  have hph2 : phi2_3 a b x = 4 * x * swF3 a b x - psi3_3 a b x := by
    simp only [swF3, phi2_3, psi3_3]
    ring
  have hdbl :
      phi2_3 a b x ^ 3 + a * phi2_3 a b x * (4 * swF3 a b x) ^ 2 +
          b * (4 * swF3 a b x) ^ 3 =
        omega2_3 a b x ^ 2 := by
    simp only [swF3, phi2_3, omega2_3]
    ring
  simp only [phi3, psi5]
  -- Abstract f, p2, o2, p3 so linear_combination closes instantaneously without degree-27 expansion
  generalize swF3 a b x = f at hf hom hph2 hdbl ⊢
  generalize phi2_3 a b x = p2 at hph2 hdbl
  generalize omega2_3 a b x = o2 at hom hdbl ⊢
  generalize psi3_3 a b x = p3 at hom hph2 ⊢
  have hred :
      o2 ^ 2 =
        64 * f ^ 4 - 48 * x ^ 2 * f ^ 2 * p3 - 16 * a * f ^ 2 * p3 +
          12 * x * f * p3 ^ 2 - p3 ^ 3 := by
    linear_combination
      -hdbl + (p2 ^ 2 + p2 * (4 * x * f - p3) + (4 * x * f - p3) ^ 2 + 16 * a * f ^ 2) * hph2 +
        64 * f ^ 3 * hf
  have hred2 :
      o2 ^ 2 + 16 * f ^ 2 * o2 + 64 * f ^ 4 - 12 * x * f * p3 ^ 2 + p3 ^ 3 = 0 := by
    linear_combination hred - 16 * f ^ 2 * hom
  linear_combination
    p3 ^ 6 * hf - 8 * f * o2 * p3 ^ 3 * hom - 16 * f * o2 ^ 2 * hred2

/-- **`ECDLP.R398.H2`**: Over an arbitrary `[CommRing R]`, the general short-Weierstrass
tripling division polynomials satisfy the exact 5-torsion identity and degree-27 curve
preservation. -/
theorem H2 {R : Type*} [CommRing R] :
    (∀ a b x : R,
      phi2_3 a b x * psi3_3 a b x ^ 2 - 4 * swF3 a b x * phi3 a b x =
        psi5 a b x) ∧
    (∀ a b x : R,
      phi3 a b x ^ 3 + a * phi3 a b x * psi3_3 a b x ^ 4 +
          b * psi3_3 a b x ^ 6 =
        swF3 a b x * (psi5 a b x - 4 * omega2_3 a b x ^ 2) ^ 2) :=
  ⟨fun a b x => triple_five_torsion_identity a b x,
   fun a b x => triple_curve_preservation a b x⟩

end ECDLP.R398
