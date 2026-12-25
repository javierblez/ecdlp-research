import Mathlib.Tactic

namespace ECDLP.R410J0

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
    (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))

def f3Sym {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  let e1 := x1 + x2 + x3
  let e2 := x1 * x2 + x2 * x3 + x3 * x1
  let e3 := x1 * x2 * x3
  e2 ^ 2 - 4 * e1 * (e3 + b)

theorem f3_eq_sym {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x1 x2 x3 = f3Sym b x1 x2 x3 := by
  unfold f3 f3Sym
  ring

theorem f3_s3_symmetric {R : Type*} [CommRing R] (b x1 x2 x3 : R) :
    f3 b x2 x1 x3 = f3 b x1 x2 x3 ∧
    f3 b x1 x3 x2 = f3 b x1 x2 x3 ∧
    f3 b x3 x2 x1 = f3 b x1 x2 x3 ∧
    f3 b x2 x3 x1 = f3 b x1 x2 x3 ∧
    f3 b x3 x1 x2 = f3 b x1 x2 x3 := by
  unfold f3
  refine ⟨by ring, by ring, by ring, by ring, by ring⟩

theorem beta_cube_eq_one {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

theorem f3_cm_equivariant {R : Type*} [CommRing R] (b beta x1 x2 x3 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    f3 b (beta * x1) (beta * x2) (beta * x3) = beta * f3 b x1 x2 x3 := by
  have h3 : beta ^ 3 = 1 := beta_cube_eq_one beta hbeta
  rw [f3_eq_sym, f3_eq_sym]
  unfold f3Sym
  linear_combination
    (beta * (x1 * x2 + x2 * x3 + x3 * x1) ^ 2 - 4 * beta * (x1 + x2 + x3) * (x1 * x2 * x3)) * h3

theorem f3_cm_equivariant_sq {R : Type*} [CommRing R] (b beta x1 x2 x3 : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    f3 b (beta ^ 2 * x1) (beta ^ 2 * x2) (beta ^ 2 * x3) = beta ^ 2 * f3 b x1 x2 x3 := by
  have h1 := f3_cm_equivariant b beta (beta * x1) (beta * x2) (beta * x3) hbeta
  have h2 := f3_cm_equivariant b beta x1 x2 x3 hbeta
  have hx1 : beta ^ 2 * x1 = beta * (beta * x1) := by ring
  have hx2 : beta ^ 2 * x2 = beta * (beta * x2) := by ring
  have hx3 : beta ^ 2 * x3 = beta * (beta * x3) := by ring
  rw [hx1, hx2, hx3, h1, h2]
  ring

theorem f3_phi_orbit_vanishes {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    f3 b x (beta * x) (beta ^ 2 * x) = 0 := by
  rw [f3_eq_sym]
  unfold f3Sym
  have he1 : x + beta * x + beta ^ 2 * x = 0 := by
    linear_combination x * hbeta
  have he2 : x * (beta * x) + (beta * x) * (beta ^ 2 * x) + (beta ^ 2 * x) * x = 0 := by
    linear_combination x ^ 2 * beta * hbeta
  rw [he1, he2]
  ring

theorem f3_dbl_linear {R : Type*} [CommRing R] (b x x3 : R) :
    f3 b x x x3 = -4 * (x ^ 3 + b) * x3 + x * (x ^ 3 - 8 * b) := by
  unfold f3
  ring

theorem f3_dbl_cleared {R : Type*} [CommRing R] (b x x3 : R)
    (hd : 4 * (x ^ 3 + b) * x3 = x * (x ^ 3 - 8 * b)) :
    f3 b x x x3 = 0 := by
  rw [f3_dbl_linear]
  linear_combination -hd

theorem f3_dbl_field {K : Type*} [Field K] (b x : K)
    (hne : 4 * (x ^ 3 + b) ≠ 0) :
    f3 b x x (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))) = 0 := by
  apply f3_dbl_cleared
  exact mul_div_cancel₀ (x * (x ^ 3 - 8 * b)) hne

theorem dbl_abscissa_eq_tangent {K : Type*} [Field K] (b x y : K)
    (hE : y ^ 2 = x ^ 3 + b) (h2y : 2 * y ≠ 0) :
    x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) = ((3 * x ^ 2) / (2 * y)) ^ 2 - 2 * x := by
  have h4y2 : (2 * y) ^ 2 ≠ 0 := pow_ne_zero 2 h2y
  have hden : 4 * (x ^ 3 + b) = (2 * y) ^ 2 := by linear_combination -4 * hE
  rw [hden]
  apply mul_right_cancel₀ h4y2
  rw [div_mul_cancel₀ _ h4y2, sub_mul, div_pow, div_mul_cancel₀ _ h4y2]
  linear_combination 8 * x * hE

theorem H2_commRing {R : Type*} [CommRing R] (b beta x1 x2 x3 x xdbl : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (f3 b x2 x1 x3 = f3 b x1 x2 x3 ∧
     f3 b x1 x3 x2 = f3 b x1 x2 x3 ∧
     f3 b x3 x2 x1 = f3 b x1 x2 x3 ∧
     f3 b x2 x3 x1 = f3 b x1 x2 x3 ∧
     f3 b x3 x1 x2 = f3 b x1 x2 x3) ∧
    f3 b (beta * x1) (beta * x2) (beta * x3) = beta * f3 b x1 x2 x3 ∧
    (4 * (x ^ 3 + b) * xdbl = x * (x ^ 3 - 8 * b) → f3 b x x xdbl = 0) :=
  ⟨f3_s3_symmetric b x1 x2 x3,
   f3_cm_equivariant b beta x1 x2 x3 hbeta,
   f3_dbl_cleared b x xdbl⟩

theorem H2 {K : Type*} [Field K] (b beta x1 x2 x3 x : K)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    (f3 b x2 x1 x3 = f3 b x1 x2 x3 ∧
     f3 b x1 x3 x2 = f3 b x1 x2 x3 ∧
     f3 b x3 x2 x1 = f3 b x1 x2 x3 ∧
     f3 b x2 x3 x1 = f3 b x1 x2 x3 ∧
     f3 b x3 x1 x2 = f3 b x1 x2 x3) ∧
    f3 b (beta * x1) (beta * x2) (beta * x3) = beta * f3 b x1 x2 x3 ∧
    (4 * (x ^ 3 + b) ≠ 0 → f3 b x x (x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b))) = 0) :=
  ⟨f3_s3_symmetric b x1 x2 x3,
   f3_cm_equivariant b beta x1 x2 x3 hbeta,
   f3_dbl_field b x⟩

end ECDLP.R410J0
