import Mathlib.Tactic

namespace ECDLP.R406J0

/-- Helper 1: Sum of SVW conjugate abscissae `X_1 + X_2 = -z * D_1`. -/
theorem svw_sum {R : Type*} [CommRing R] (s z t : R) :
    let D1 : R := 2 * (1 + t ^ 2)
    let X1 : R := -z * (1 + t ^ 2) - 2 * s * z * t
    let X2 : R := -z * (1 + t ^ 2) + 2 * s * z * t
    X1 + X2 = -z * D1 := by
  intro D1 X1 X2
  dsimp only [D1, X1, X2]
  ring

/-- Helper 2: Product of SVW conjugate abscissae `X_1 * X_2 = z^2 * ((1 + t^2)^2 + 12 * t^2)`
    whenever `s^2 = -3`. -/
theorem svw_prod {R : Type*} [CommRing R] (s z t : R) (hs : s ^ 2 = -3) :
    let X1 : R := -z * (1 + t ^ 2) - 2 * s * z * t
    let X2 : R := -z * (1 + t ^ 2) + 2 * s * z * t
    X1 * X2 = z ^ 2 * ((1 + t ^ 2) ^ 2 + 12 * t ^ 2) := by
  intro X1 X2
  dsimp only [X1, X2]
  linear_combination -(4 * z ^ 2 * t ^ 2) * hs

/-- Helper 3: General Eisenstein norm identity for conjugate cubes:
    for `s^2 = -3`, `((A - s*B)^3 + c) * ((A + s*B)^3 + c) =
    (A^3 - 9*A*B^2 + c)^2 + 3*(3*A^2*B - 3*B^3)^2`. -/
theorem eisenstein_cube_norm {R : Type*} [CommRing R] (s A B c : R) (hs : s ^ 2 = -3) :
    ((A - s * B) ^ 3 + c) * ((A + s * B) ^ 3 + c) =
      (A ^ 3 - 9 * A * B ^ 2 + c) ^ 2 + 3 * (3 * A ^ 2 * B - 3 * B ^ 3) ^ 2 := by
  have hs3 : s ^ 3 = -3 * s := by
    calc
      s ^ 3 = s ^ 2 * s := by ring
      _ = (-3) * s := by rw [hs]
      _ = -3 * s := by ring
  have h1 : (A - s * B) ^ 3 + c = (A ^ 3 - 9 * A * B ^ 2 + c) - s * (3 * A ^ 2 * B - 3 * B ^ 3) := by
    linear_combination (3 * A * B ^ 2) * hs - (B ^ 3) * hs3
  have h2 : (A + s * B) ^ 3 + c = (A ^ 3 - 9 * A * B ^ 2 + c) + s * (3 * A ^ 2 * B - 3 * B ^ 3) := by
    linear_combination (3 * A * B ^ 2) * hs + (B ^ 3) * hs3
  rw [h1, h2]
  linear_combination -((3 * A ^ 2 * B - 3 * B ^ 3) ^ 2) * hs

/-- Main theorem `ECDLP.R406J0.H1`: SVW conjugate abscissa pairing and Eisenstein norm
    `G_1 * G_2` on `y^2 = x^3 + b` over any commutative ring `R` with `s^2 = -3`. -/
theorem H1 {R : Type*} [CommRing R] (s z t b : R) (hs : s ^ 2 = -3) :
    let D1 : R := 2 * (1 + t ^ 2)
    let A : R := -z * (1 + t ^ 2)
    let B : R := 2 * z * t
    let X1 : R := -z * (1 + t ^ 2) - 2 * s * z * t
    let X2 : R := -z * (1 + t ^ 2) + 2 * s * z * t
    let G1 : R := X1 ^ 3 + b * D1 ^ 3
    let G2 : R := X2 ^ 3 + b * D1 ^ 3
    X1 + X2 = -z * D1 ∧
    X1 * X2 = z ^ 2 * ((1 + t ^ 2) ^ 2 + 12 * t ^ 2) ∧
    G1 * G2 = (A ^ 3 - 9 * A * B ^ 2 + b * D1 ^ 3) ^ 2 + 3 * (3 * A ^ 2 * B - 3 * B ^ 3) ^ 2 := by
  intro D1 A B X1 X2 G1 G2
  refine ⟨svw_sum s z t, svw_prod s z t hs, ?_⟩
  have hX1 : X1 = A - s * B := by dsimp only [X1, A, B]; ring
  have hX2 : X2 = A + s * B := by dsimp only [X2, A, B]; ring
  dsimp only [G1, G2]
  rw [hX1, hX2]
  exact eisenstein_cube_norm s A B (b * D1 ^ 3) hs

/-- Field-level affine corollary: when `D_1 = 2*(1 + t^2) ≠ 0`, setting `x_1 = X_1 / D_1`
    and `x_2 = X_2 / D_1` gives `x_1 + x_2 = -z` and
    `(x_1^3 + b) * (x_2^3 + b) = G_1 * G_2 / D_1^6`. -/
theorem H1_field {K : Type*} [Field K] (s z t b : K) (hs : s ^ 2 = -3)
    (hD : 2 * (1 + t ^ 2) ≠ 0) :
    let D1 : K := 2 * (1 + t ^ 2)
    let A : K := -z * (1 + t ^ 2)
    let B : K := 2 * z * t
    let X1 : K := -z * (1 + t ^ 2) - 2 * s * z * t
    let X2 : K := -z * (1 + t ^ 2) + 2 * s * z * t
    let x1 : K := X1 / D1
    let x2 : K := X2 / D1
    x1 + x2 = -z ∧
    (x1 ^ 3 + b) * (x2 ^ 3 + b) =
      ((A ^ 3 - 9 * A * B ^ 2 + b * D1 ^ 3) ^ 2 + 3 * (3 * A ^ 2 * B - 3 * B ^ 3) ^ 2) / D1 ^ 6 := by
  intro D1 A B X1 X2 x1 x2
  rcases H1 s z t b hs with ⟨hsum, _, hnorm⟩
  have hD_ne : D1 ≠ 0 := hD
  have hD3_ne : D1 ^ 3 ≠ 0 := pow_ne_zero 3 hD_ne
  have hD6_ne : D1 ^ 6 ≠ 0 := pow_ne_zero 6 hD_ne
  constructor
  · dsimp only [x1, x2]
    rw [← add_div, hsum, mul_div_cancel_right₀ (-z) hD_ne]
  · have hg1 : x1 ^ 3 + b = (X1 ^ 3 + b * D1 ^ 3) / D1 ^ 3 := by
      dsimp only [x1]
      rw [div_pow, eq_div_iff hD3_ne, add_mul, div_mul_cancel₀ _ hD3_ne]
    have hg2 : x2 ^ 3 + b = (X2 ^ 3 + b * D1 ^ 3) / D1 ^ 3 := by
      dsimp only [x2]
      rw [div_pow, eq_div_iff hD3_ne, add_mul, div_mul_cancel₀ _ hD3_ne]
    rw [hg1, hg2, div_mul_div_comm, ← pow_add, show (3 : ℕ) + 3 = 6 by rfl, hnorm]

end ECDLP.R406J0
