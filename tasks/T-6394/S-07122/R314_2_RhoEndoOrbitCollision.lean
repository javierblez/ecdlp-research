import Mathlib.Tactic

namespace ECDLP.R314

/-- Exact `j=0` GLV `mu_3`-orbit Pollard's Rho collision equation (`sqrt(3)` speedup on secp256k1). -/
theorem rho_endo_orbit_collision {G : Type*} [AddCommGroup G]
    (G0 Q : G) (a1 b1 a2 b2 lam : ℤ)
    (hcol : a1 • G0 + b1 • Q = lam • (a2 • G0 + b2 • Q)) :
    (a1 - lam * a2) • G0 = (lam * b2 - b1) • Q := by
  have h1 : a1 • G0 + b1 • Q = (lam * a2) • G0 + (lam * b2) • Q := by
    rw [hcol, smul_add, ← mul_zsmul, ← mul_zsmul]
  have hsub : (a1 • G0 + b1 • Q) - ((lam * a2) • G0 + b1 • Q) =
      ((lam * a2) • G0 + (lam * b2) • Q) - ((lam * a2) • G0 + b1 • Q) := by
    rw [h1]
  calc (a1 - lam * a2) • G0 = (a1 • G0 + b1 • Q) - ((lam * a2) • G0 + b1 • Q) := by rw [sub_zsmul]; abel
    _ = ((lam * a2) • G0 + (lam * b2) • Q) - ((lam * a2) • G0 + b1 • Q) := hsub
    _ = (lam * b2 - b1) • Q := by rw [sub_zsmul]; abel

end ECDLP.R314
