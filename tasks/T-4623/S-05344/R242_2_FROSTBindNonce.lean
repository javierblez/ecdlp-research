import Mathlib.Tactic

namespace FROSTBindNonce

theorem frost_binding_nonce_agg {G : Type*} [AddCommGroup G]
    (d1 rho1 e1 d2 rho2 e2 : ℤ) (G0 : G) :
    (d1 + rho1 * e1) • G0 + (d2 + rho2 * e2) • G0 =
    (d1 • G0 + rho1 • (e1 • G0)) + (d2 • G0 + rho2 • (e2 • G0)) := by
  rw [add_zsmul, add_zsmul, mul_zsmul, mul_zsmul]

end FROSTBindNonce
