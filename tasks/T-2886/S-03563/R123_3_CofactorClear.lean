import Mathlib

namespace T0001_R123_3

/-- Cofactor-clearing projection into prime-order subgroup `E[r]` in any `AddCommGroup`:
if `(h * r) • P = 0` (group order `h * r`), then `r • (h • P) = 0`, so `h • P ∈ E[r]`. -/
theorem cofactor_clearing_projects_to_Er {G : Type*} [AddCommGroup G] (P : G) (h r : ℕ)
    (hord : (h * r) • P = 0) :
    r • (h • P) = 0 := by
  rw [← mul_nsmul, hord]

end T0001_R123_3
