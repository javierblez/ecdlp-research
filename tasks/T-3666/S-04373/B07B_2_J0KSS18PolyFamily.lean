import Mathlib.Tactic.Ring

namespace B07B_2

def kss18_r343 (x : ℤ) : ℤ := x ^ 6 + 37 * x ^ 3 + 343
def kss18_t7 (x : ℤ) : ℤ := x ^ 4 + 16 * x + 7
def kss18_p21 (x : ℤ) : ℤ :=
  x ^ 8 + 5 * x ^ 7 + 7 * x ^ 6 + 37 * x ^ 5 + 188 * x ^ 4 +
    259 * x ^ 3 + 343 * x ^ 2 + 1763 * x + 2401

/-- Exact KSS18 group-order cofactor identity (cleared of 21):
    `21 * (p(x) + 1 - t(x)) = (x^2 + 5*x + 7) * (343 * r(x))`. -/
theorem kss18_cofactor_order (x : ℤ) :
    kss18_p21 x + 21 - 3 * kss18_t7 x = (x ^ 2 + 5 * x + 7) * kss18_r343 x := by
  unfold kss18_p21 kss18_t7 kss18_r343
  ring

/-- Exact KSS18 `D = 3` (`j = 0`) CM discriminant identity (`147 * (4*p - t^2) = (21*y)^2`):
    `28 * p21(x) - 3 * t7(x)^2 = (5*x^4 + 14*x^3 + 94*x + 259)^2`. -/
theorem kss18_cm_discriminant_D3 (x : ℤ) :
    28 * kss18_p21 x - 3 * (kss18_t7 x) ^ 2 = (5 * x ^ 4 + 14 * x ^ 3 + 94 * x + 259) ^ 2 := by
  unfold kss18_p21 kss18_t7
  ring

/-- Exact `k = 18` final-exponentiation cyclotomic factorization over any `CommRing R`. -/
theorem final_exp_k18_factor {R : Type*} [CommRing R] (p : R) :
    (p ^ 9 - 1) * (p ^ 3 + 1) * (p ^ 6 - p ^ 3 + 1) = p ^ 18 - 1 := by
  ring

end B07B_2
