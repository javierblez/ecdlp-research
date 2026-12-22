import Mathlib.Tactic

namespace ECDLP.R311

/-- Exact Pohlig-Hellman `p`-adic digit lifting step in a `p^2`-torsion subgroup. -/
theorem pohlig_prime_power_lift {G : Type*} [AddCommGroup G]
    (G0 Q Q1 : G) (d d0 d1 p : ℤ)
    (hQ : Q = d • G0) (hp : (p ^ 2) • G0 = 0)
    (hd : d = d0 + d1 * p) (hQ1 : Q1 = Q - d0 • G0) :
    (p • Q = d0 • (p • G0)) ∧ (Q1 = d1 • (p • G0)) := by
  constructor
  · calc p • Q = (p * (d0 + d1 * p)) • G0 := by rw [hQ, hd, ← mul_zsmul]
      _ = (d0 * p + d1 * p ^ 2) • G0 := by congr 1; ring
      _ = d0 • (p • G0) + d1 • ((p ^ 2) • G0) := by rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = d0 • (p • G0) := by rw [hp, smul_zero, add_zero]
  · rw [hQ1, hQ, hd, add_zsmul, ← mul_zsmul]
    abel

end ECDLP.R311
