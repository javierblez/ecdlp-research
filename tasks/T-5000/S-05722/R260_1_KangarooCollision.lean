import Mathlib.Tactic

namespace ECDLP.R260

/-- Pollard's Kangaroo tame-wild distinguished-point collision identity:
    if tame reaches `(b + dT) • P`, wild reaches `Q + dW • P` with `Q = d • P`,
    and they collide, then `((b + dT - dW) - d) • P = 0`. -/
theorem kangaroo_tame_wild_collision {G : Type*} [AddCommGroup G]
    (P Q : G) (b dT dW d : ℤ)
    (hQ : Q = d • P)
    (hcoll : (b + dT) • P = Q + dW • P) :
    ((b + dT - dW) - d) • P = 0 := by
  rw [hQ, ← add_zsmul] at hcoll
  have hsub : (b + dT) • P - (d + dW) • P = 0 := sub_eq_zero.mpr hcoll
  rw [sub_eq_add_neg, ← neg_zsmul, ← add_zsmul] at hsub
  have hexp : b + dT + -(d + dW) = (b + dT - dW) - d := by ring
  rwa [hexp] at hsub

end ECDLP.R260
