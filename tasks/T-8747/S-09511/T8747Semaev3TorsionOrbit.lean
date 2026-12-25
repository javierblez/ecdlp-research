import Mathlib.Tactic

namespace ECDLP.R410J0

def f3 {R : Type*} [CommRing R] (b x1 x2 x3 : R) : R :=
  (x1 - x2) ^ 2 * x3 ^ 2 -
    2 * (x1 * x2 * (x1 + x2) + 2 * b) * x3 +
    (x1 ^ 2 * x2 ^ 2 - 4 * b * (x1 + x2))

def psi3 {R : Type*} [CommRing R] (b x : R) : R :=
  3 * x * (x ^ 3 + 4 * b)

theorem beta_cube_eq_one {R : Type*} [CommRing R] (beta : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) : beta ^ 3 = 1 := by
  linear_combination (beta - 1) * hbeta

theorem f3_diagonal_eq_neg_psi3 {R : Type*} [CommRing R] (b x : R) :
    f3 b x x x = -3 * x * (x ^ 3 + 4 * b) ∧ f3 b x x x = -psi3 b x := by
  unfold f3 psi3
  exact ⟨by ring, by ring⟩

theorem psi3_cm_equivariant {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    psi3 b (beta * x) = beta * psi3 b x := by
  have h3 : beta ^ 3 = 1 := beta_cube_eq_one beta hbeta
  unfold psi3
  linear_combination 3 * beta * x ^ 4 * h3

theorem f3_cm_orbit_vanishes {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    f3 b x (beta * x) (beta ^ 2 * x) = 0 := by
  have he1 : x + beta * x + beta ^ 2 * x = 0 := by
    linear_combination x * hbeta
  have he2 : x * (beta * x) + (beta * x) * (beta ^ 2 * x) + (beta ^ 2 * x) * x = 0 := by
    linear_combination x ^ 2 * beta * hbeta
  have hsym : f3 b x (beta * x) (beta ^ 2 * x) =
      (x * (beta * x) + (beta * x) * (beta ^ 2 * x) + (beta ^ 2 * x) * x) ^ 2 -
        4 * (x + beta * x + beta ^ 2 * x) * (x * (beta * x) * (beta ^ 2 * x) + b) := by
    unfold f3
    ring
  rw [hsym, he1, he2]
  ring

theorem cm_orbit_collinear_factorization {R : Type*} [CommRing R] (b beta x y X : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) (hE : y ^ 2 = x ^ 3 + b) :
    (X - x) * (X - beta * x) * (X - beta ^ 2 * x) = X ^ 3 + b - y ^ 2 := by
  have h3 : beta ^ 3 = 1 := beta_cube_eq_one beta hbeta
  linear_combination
    (-X ^ 2 * x + X * x ^ 2 * beta) * hbeta - x ^ 3 * h3 + hE

theorem dbl_sub_x_eq_f3_diag {K : Type*} [Field K] (b x : K)
    (hne : 4 * (x ^ 3 + b) ≠ 0) :
    x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) - x = f3 b x x x / (4 * (x ^ 3 + b)) := by
  apply mul_right_cancel₀ hne
  rw [sub_mul, div_mul_cancel₀ _ hne, div_mul_cancel₀ _ hne]
  unfold f3
  ring

theorem dbl_eq_x_iff_f3_diag_zero {K : Type*} [Field K] (b x : K)
    (hne : 4 * (x ^ 3 + b) ≠ 0) :
    x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) = x ↔ f3 b x x x = 0 := by
  constructor
  · intro h
    have hs : x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) - x = 0 := sub_eq_zero.mpr h
    rw [dbl_sub_x_eq_f3_diag b x hne] at hs
    exact (div_eq_zero_iff.mp hs).resolve_right hne
  · intro hf
    have hs : x * (x ^ 3 - 8 * b) / (4 * (x ^ 3 + b)) - x = 0 := by
      rw [dbl_sub_x_eq_f3_diag b x hne, hf, zero_div]
    exact sub_eq_zero.mp hs

theorem H3 {R : Type*} [CommRing R] (b beta x : R)
    (hbeta : beta ^ 2 + beta + 1 = 0) :
    f3 b x x x = -3 * x * (x ^ 3 + 4 * b) ∧
    f3 b x x x = -psi3 b x ∧
    f3 b x (beta * x) (beta ^ 2 * x) = 0 :=
  ⟨(f3_diagonal_eq_neg_psi3 b x).1,
   (f3_diagonal_eq_neg_psi3 b x).2,
   f3_cm_orbit_vanishes b beta x hbeta⟩

end ECDLP.R410J0
