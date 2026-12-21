import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Module.ZMod

/-!
# R127.3: 2-Party FROST Group-Nonce Aggregation
In any AddCommGroup, combining two participants' hiding and binding nonces
`D1 = d1 • G`, `E1 = e1 • G`, `D2 = d2 • G`, `E2 = e2 • G` with binding factors `rho1, rho2`
yields the group commitment `R = (D1 + rho1 • E1) + (D2 + rho2 • E2) = ((d1 + rho1 * e1) + (d2 + rho2 * e2)) • G`.
-/

theorem frost_two_party_group_nonce
    {G : Type*} [AddCommGroup G]
    (gen D1 E1 D2 E2 : G)
    (d1 e1 d2 e2 rho1 rho2 : ℤ)
    (hD1 : D1 = d1 • gen) (hE1 : E1 = e1 • gen)
    (hD2 : D2 = d2 • gen) (hE2 : E2 = e2 • gen) :
    (D1 + rho1 • E1) + (D2 + rho2 • E2) =
      ((d1 + rho1 * e1) + (d2 + rho2 * e2)) • gen := by
  rw [hD1, hE1, hD2, hE2, ← mul_zsmul, ← mul_zsmul, ← add_zsmul, ← add_zsmul, ← add_zsmul]
