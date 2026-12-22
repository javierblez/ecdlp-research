import Mathlib.Tactic

namespace ECDLP.R268J0

/-- Cyclotomic Phi_12(psi) = 0 relation on BLS12 G_2:
    if `r • Q = 0` and `r = u^4 - u^2 + 1`, then `u^4 • Q - u^2 • Q + Q = 0`. -/
theorem glv4_phi12_annihilate {G : Type*} [AddCommGroup G]
    (Q : G) (u r : ℤ)
    (hord : r • Q = 0)
    (hr : r = u ^ 4 - u ^ 2 + 1) :
    u ^ 4 • Q - u ^ 2 • Q + Q = 0 := by
  have h1 : u ^ 4 • Q - u ^ 2 • Q + Q = (u ^ 4 - u ^ 2 + 1) • Q := by module
  rw [h1, ← hr, hord]

end ECDLP.R268J0
