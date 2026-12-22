import Mathlib.Tactic

namespace ECDLP.R259J0

/-- D-type sextic-twist embedding (e.g., BLS12-381 G_2: `y'^2 = x'^3 + 4*(1 + u)`):
    given `w^6 = xi`, `w_inv * w = 1`, and `y'^2 = x'^3 + b * xi`,
    the map `(x', y') |-> (x' * w_inv^2, y' * w_inv^3)` lands on `Y^2 = X^3 + b`. -/
theorem sextic_twist_dtype_embed {R : Type*} [CommRing R]
    (x' y' b xi w w_inv : R)
    (hw6 : w ^ 6 = xi)
    (hwinv : w_inv * w = 1)
    (hE' : y' ^ 2 = x' ^ 3 + b * xi) :
    (y' * w_inv ^ 3) ^ 2 = (x' * w_inv ^ 2) ^ 3 + b := by
  have h1 : (w_inv * w) ^ 6 = 1 := by rw [hwinv, one_pow]
  have h2 : w_inv ^ 6 * xi = 1 := by
    rw [← hw6]
    linear_combination h1
  linear_combination w_inv ^ 6 * hE' + b * h2

end ECDLP.R259J0
