import Mathlib.Tactic

namespace ECDLP.R259

/-- Pollard's rho tortoise-hare collision yields a vanishing linear combination of `P`:
    if `(a1 + b1 * d) • P = (a2 + b2 * d) • P`, then `((a1 - a2) + (b1 - b2) * d) • P = 0`. -/
theorem pollard_collision_zero {G : Type*} [AddCommGroup G]
    (P : G) (a1 b1 a2 b2 d : ℤ)
    (hcoll : (a1 + b1 * d) • P = (a2 + b2 * d) • P) :
    ((a1 - a2) + (b1 - b2) * d) • P = 0 := by
  have hsub : (a1 + b1 * d) • P - (a2 + b2 * d) • P = 0 := sub_eq_zero.mpr hcoll
  rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul] at hsub
  have hexp : a1 + b1 * d + -(a2 + b2 * d) = (a1 - a2) + (b1 - b2) * d := by ring
  rwa [hexp] at hsub

end ECDLP.R259
