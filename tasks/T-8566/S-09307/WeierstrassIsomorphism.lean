import Mathlib.Tactic

namespace ECDLP.R374

/-- Short Weierstrass discriminant `Δ = -16 * (4 * a^3 + 27 * b^2)`. -/
def disc {R : Type*} [CommRing R] (a b : R) : R :=
  -16 * (4 * a ^ 3 + 27 * b ^ 2)

/-- Short Weierstrass `j`-invariant `j = 1728 * (4 * a^3) / (4 * a^3 + 27 * b^2)`. -/
def jInv {K : Type*} [Field K] (a b : K) : K :=
  1728 * (4 * a ^ 3) / (4 * a ^ 3 + 27 * b ^ 2)

/-- Curve preservation: `phi_u(x, y) = (u^2 * x, u^3 * y)` maps `E_{a,b}` into `E_{u^4 a, u^6 b}`. -/
theorem curve_preserve {R : Type*} [CommRing R] (a b u x y : R)
    (h : y ^ 2 = x ^ 3 + a * x + b) :
    (u ^ 3 * y) ^ 2 = (u ^ 2 * x) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x) + u ^ 6 * b := by
  calc
    (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
    _ = u ^ 6 * (x ^ 3 + a * x + b) := by rw [h]
    _ = (u ^ 2 * x) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x) + u ^ 6 * b := by ring

/-- Discriminant scaling: `Δ(u^4 * a, u^6 * b) = u^12 * Δ(a, b)` over any commutative ring. -/
theorem disc_scaling {R : Type*} [CommRing R] (a b u : R) :
    disc (u ^ 4 * a) (u ^ 6 * b) = u ^ 12 * disc a b := by
  dsimp only [disc]
  ring

/-- Cleared-denominator `j`-invariant identity over any commutative ring. -/
theorem jInv_cleared {R : Type*} [CommRing R] (a b u : R) :
    1728 * (4 * (u ^ 4 * a) ^ 3) * (4 * a ^ 3 + 27 * b ^ 2) =
      1728 * (4 * a ^ 3) * (4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2) := by
  ring

/-- `j`-invariant invariance: `j(u^4 * a, u^6 * b) = j(a, b)` over any field with `u ≠ 0`. -/
theorem jInv_invariant {K : Type*} [Field K] (a b u : K) (hu : u ≠ 0) :
    jInv (u ^ 4 * a) (u ^ 6 * b) = jInv a b := by
  dsimp only [jInv]
  have hu12 : u ^ 12 ≠ 0 := pow_ne_zero 12 hu
  have hnum : 1728 * (4 * (u ^ 4 * a) ^ 3) = u ^ 12 * (1728 * (4 * a ^ 3)) := by ring
  have hden : 4 * (u ^ 4 * a) ^ 3 + 27 * (u ^ 6 * b) ^ 2 = u ^ 12 * (4 * a ^ 3 + 27 * b ^ 2) := by ring
  rw [hnum, hden, mul_div_mul_left _ _ hu12]

/-- Collinear chord slope scaling and chord-addition homomorphism:
    `λ' = u * λ`, `x3' = u^2 * x3`, and `y3' = u^3 * y3`. -/
theorem chord_slope_and_add_scaling {K : Type*} [Field K] (u x1 y1 x2 y2 : K)
    (hu : u ≠ 0) (hx : x1 ≠ x2) :
    let lam : K := (y2 - y1) / (x2 - x1)
    let x3 : K := lam ^ 2 - x1 - x2
    let y3 : K := lam * (x1 - x3) - y1
    let lam' : K := (u ^ 3 * y2 - u ^ 3 * y1) / (u ^ 2 * x2 - u ^ 2 * x1)
    let x3' : K := lam' ^ 2 - u ^ 2 * x1 - u ^ 2 * x2
    let y3' : K := lam' * (u ^ 2 * x1 - x3') - u ^ 3 * y1
    lam' = u * lam ∧ x3' = u ^ 2 * x3 ∧ y3' = u ^ 3 * y3 := by
  intro lam x3 y3 lam' x3' y3'
  have hdx : x2 - x1 ≠ 0 := sub_ne_zero.mpr hx.symm
  have hlam : lam' = u * lam := by
    dsimp only [lam', lam]
    field_simp [hu, hdx]
  have hx3 : x3' = u ^ 2 * x3 := by
    dsimp only [x3', x3]
    rw [hlam]
    ring
  have hy3 : y3' = u ^ 3 * y3 := by
    dsimp only [y3', y3]
    rw [hlam, hx3]
    ring
  exact ⟨hlam, hx3, hy3⟩

/-- Tangent doubling slope scaling and doubling homomorphism:
    `λ_dbl' = u * λ_dbl`, `x2' = u^2 * x2`, and `y2' = u^3 * y2`. -/
theorem tangent_slope_and_dbl_scaling {K : Type*} [Field K] (a u x1 y1 : K)
    (h2 : (2 : K) ≠ 0) (hu : u ≠ 0) (hy : y1 ≠ 0) :
    let lam : K := (3 * x1 ^ 2 + a) / (2 * y1)
    let x3 : K := lam ^ 2 - 2 * x1
    let y3 : K := lam * (x1 - x3) - y1
    let lam' : K := (3 * (u ^ 2 * x1) ^ 2 + u ^ 4 * a) / (2 * (u ^ 3 * y1))
    let x3' : K := lam' ^ 2 - 2 * (u ^ 2 * x1)
    let y3' : K := lam' * (u ^ 2 * x1 - x3') - u ^ 3 * y1
    lam' = u * lam ∧ x3' = u ^ 2 * x3 ∧ y3' = u ^ 3 * y3 := by
  intro lam x3 y3 lam' x3' y3'
  have hlam : lam' = u * lam := by
    dsimp only [lam', lam]
    field_simp [h2, hu, hy]
  have hx3 : x3' = u ^ 2 * x3 := by
    dsimp only [x3', x3]
    rw [hlam]
    ring
  have hy3 : y3' = u ^ 3 * y3 := by
    dsimp only [y3', y3]
    rw [hlam, hx3]
    ring
  exact ⟨hlam, hx3, hy3⟩

/-- Exact two-sided inverse `phi_{u⁻¹}(phi_u(x, y)) = (x, y)` for `u ≠ 0`. -/
theorem phi_u_inv {K : Type*} [Field K] (u x y : K) (hu : u ≠ 0) :
    (u⁻¹) ^ 2 * (u ^ 2 * x) = x ∧ (u⁻¹) ^ 3 * (u ^ 3 * y) = y := by
  constructor
  · field_simp [hu]
  · field_simp [hu]

/-- Main theorem `ECDLP.R374.H1`: packages curve preservation, discriminant scaling `u^12`,
    `j`-invariance, chord slope scaling `u * λ`, and affine addition homomorphism over any `Field K`. -/
theorem H1 {K : Type*} [Field K] (a b u x1 y1 x2 y2 : K)
    (hu : u ≠ 0) (hx : x1 ≠ x2)
    (h1 : y1 ^ 2 = x1 ^ 3 + a * x1 + b) :
    ((u ^ 3 * y1) ^ 2 = (u ^ 2 * x1) ^ 3 + (u ^ 4 * a) * (u ^ 2 * x1) + u ^ 6 * b) ∧
    (disc (u ^ 4 * a) (u ^ 6 * b) = u ^ 12 * disc a b) ∧
    (jInv (u ^ 4 * a) (u ^ 6 * b) = jInv a b) ∧
    (let lam : K := (y2 - y1) / (x2 - x1)
     let x3 : K := lam ^ 2 - x1 - x2
     let y3 : K := lam * (x1 - x3) - y1
     let lam' : K := (u ^ 3 * y2 - u ^ 3 * y1) / (u ^ 2 * x2 - u ^ 2 * x1)
     let x3' : K := lam' ^ 2 - u ^ 2 * x1 - u ^ 2 * x2
     let y3' : K := lam' * (u ^ 2 * x1 - x3') - u ^ 3 * y1
     lam' = u * lam ∧ x3' = u ^ 2 * x3 ∧ y3' = u ^ 3 * y3) :=
  ⟨curve_preserve a b u x1 y1 h1,
   disc_scaling a b u,
   jInv_invariant a b u hu,
   chord_slope_and_add_scaling u x1 y1 x2 y2 hu hx⟩

end ECDLP.R374
