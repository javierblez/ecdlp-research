import Mathlib

namespace ECDLP.R1020

/-- Cleared-denominator numerator of the `a = 0` affine doubling map:
`x(2P) = N_x(x,b) / D_x(x,b)`. -/
def Nx {R : Type*} [CommRing R] (x b : R) : R :=
  x * (x ^ 3 - 8 * b)

/-- Cleared-denominator denominator of the `a = 0` affine doubling map. -/
def Dx {R : Type*} [CommRing R] (x b : R) : R :=
  4 * (x ^ 3 + b)

/-- The nontrivial cube-root parametrization: `β^2 + β + 1 = 0` implies
`β^3 = 1` in any commutative ring. -/
theorem beta_cube_eq_one {R : Type*} [CommRing R] (β : R)
    (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  calc β ^ 3 = (β - 1) * (β ^ 2 + β + 1) + 1 := by ring
    _ = (β - 1) * 0 + 1 := by rw [hβ]
    _ = 1 := by ring

/-- `φ`-equivariance of the cleared-denominator doubling numerator under
`φ(x,y) = (β x, y)` with `β^3 = 1`:
`N_x(β x, b) = β N_x(x, b)`. -/
theorem Nx_phi_equivariant {R : Type*} [CommRing R]
    (β x b : R) (hβ : β ^ 3 = 1) :
    Nx (β * x) b = β * Nx x b := by
  unfold Nx
  rw [mul_pow, hβ, one_mul]
  ring

/-- `φ`-invariance of the cleared-denominator doubling denominator:
`D_x(β x, b) = D_x(x, b)` when `β^3 = 1`. -/
theorem Dx_phi_invariant {R : Type*} [CommRing R]
    (β x b : R) (hβ : β ^ 3 = 1) :
    Dx (β * x) b = Dx x b := by
  unfold Dx
  rw [mul_pow, hβ, one_mul]

/-- Exact degree-4 Lattès numerator identity on `u = x^3`:
`N_x(x,b)^3 = u (u - 8b)^3`. -/
theorem Nx_cube_eq_lattes {R : Type*} [CommRing R] (x b : R) :
    (Nx x b) ^ 3 = (x ^ 3) * (x ^ 3 - 8 * b) ^ 3 := by
  unfold Nx
  rw [mul_pow]

/-- Exact Lattès denominator identity on `u = x^3`:
`D_x(x,b)^3 = 64 (u + b)^3`. -/
theorem Dx_cube_eq_lattes {R : Type*} [CommRing R] (x b : R) :
    (Dx x b) ^ 3 = 64 * (x ^ 3 + b) ^ 3 := by
  unfold Dx
  ring

/-- The descended rational self-map `F_b(u)` on `u = x^3` whose numerator is
`N_x^3` and denominator is `D_x^3`. -/
noncomputable def lattesMapU {K : Type*} [Field K] (u b : K) : K :=
  (u * (u - 8 * b) ^ 3) / (64 * (u + b) ^ 3)

/-- Substituting `u = x^3`, the cleared-denominator map descends to
`u(2P) = F_b(u)` in `K`. -/
theorem lattesMapU_eq {K : Type*} [Field K] (x b : K)
    (_hden : 64 * (x ^ 3 + b) ^ 3 ≠ 0) :
    lattesMapU (x ^ 3) b = (Nx x b) ^ 3 / (Dx x b) ^ 3 := by
  unfold lattesMapU Nx Dx
  simp only [mul_pow]
  norm_num

/-- Combined `ECDLP.R1020.H1` statement: for any nontrivial cube root
`β^2 + β + 1 = 0`, the cleared-denominator doubling pair is `φ`-equivariant
and descends to the exact degree-4 Lattès self-map in `u = x^3`. -/
theorem H1 {R : Type*} [CommRing R] (β x b : R)
    (hβ : β ^ 2 + β + 1 = 0) :
    Nx (β * x) b = β * Nx x b ∧
    Dx (β * x) b = Dx x b ∧
    (Nx x b) ^ 3 = x ^ 3 * (x ^ 3 - 8 * b) ^ 3 ∧
    (Dx x b) ^ 3 = 64 * (x ^ 3 + b) ^ 3 := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  exact ⟨Nx_phi_equivariant β x b hβ3,
    Dx_phi_invariant β x b hβ3,
    Nx_cube_eq_lattes x b,
    Dx_cube_eq_lattes x b⟩

end ECDLP.R1020
