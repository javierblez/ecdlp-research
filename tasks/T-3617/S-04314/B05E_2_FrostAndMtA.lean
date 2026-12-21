import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B05E_2

/-- FROST 2-party threshold Schnorr completeness over any `AddCommGroup G`:
    if Lagrange-weighted shares reconstruct `lam1 * s1 + lam2 * s2 = d` with `Q = d•P`,
    `R1 = k1•P`, `R2 = k2•P`, then partial signatures `z_i = k_i + e * lam_i * s_i`
    sum to a valid Schnorr signature `(z1 + z2)•P = (R1 + R2) + e•Q`. -/
theorem frost_2party_complete {G : Type*} [AddCommGroup G]
    (P Q R1 R2 : G) (d k1 k2 lam1 lam2 s1 s2 e : ℤ)
    (hrec : lam1 * s1 + lam2 * s2 = d)
    (hQ : Q = d • P) (hR1 : R1 = k1 • P) (hR2 : R2 = k2 • P) :
    ((k1 + e * lam1 * s1) + (k2 + e * lam2 * s2)) • P = (R1 + R2) + e • Q := by
  rw [hQ, hR1, hR2, ← hrec, add_zsmul, add_zsmul, add_zsmul, ← mul_zsmul,
      mul_add, add_zsmul]
  have hm1 : e * (lam1 * s1) = e * lam1 * s1 := by ring
  have hm2 : e * (lam2 * s2) = e * lam2 * s2 := by ring
  rw [hm1, hm2]
  abel

/-- 2-party threshold ECDSA Multiplicative-to-Additive (MtA) share conversion over any `CommRing R`:
    if `(α1, β1)` converts `k1*d2 = α1 + β1` and `(α2, β2)` converts `k2*d1 = α2 + β2`,
    then local additive shares `u1 = k1*d1 + α1 + β2` and `u2 = k2*d2 + α2 + β1`
    satisfy `u1 + u2 = (k1 + k2) * (d1 + d2)`. -/
theorem ecdsa_mta_share_conversion {R : Type*} [CommRing R]
    (k1 k2 d1 d2 a1 b1 a2 b2 : R)
    (hmta1 : a1 + b1 = k1 * d2)
    (hmta2 : a2 + b2 = k2 * d1) :
    (k1 * d1 + a1 + b2) + (k2 * d2 + a2 + b1) = (k1 + k2) * (d1 + d2) := by
  calc
    (k1 * d1 + a1 + b2) + (k2 * d2 + a2 + b1)
        = k1 * d1 + k2 * d2 + (a1 + b1) + (a2 + b2) := by ring
    _ = k1 * d1 + k2 * d2 + k1 * d2 + k2 * d1 := by rw [hmta1, hmta2]
    _ = (k1 + k2) * (d1 + d2) := by ring

end B05E_2
