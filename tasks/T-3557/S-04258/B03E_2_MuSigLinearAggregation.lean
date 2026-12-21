import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B03E_2

/-- 2-party MuSig2 weighted multi-signature completeness:
    with `Q_agg = a1•Q1 + a2•Q2`, `R = R1 + R2`, partial signatures `s_i = k_i + e*a_i*d_i`
    sum to a valid Schnorr signature under `Q_agg`. -/
theorem musig_weighted_completeness {G : Type*} [AddCommGroup G]
    (P Q1 Q2 R1 R2 : G) (d1 d2 k1 k2 a1 a2 e : ℤ)
    (hQ1 : Q1 = d1 • P) (hQ2 : Q2 = d2 • P)
    (hR1 : R1 = k1 • P) (hR2 : R2 = k2 • P) :
    ((k1 + e * a1 * d1) + (k2 + e * a2 * d2)) • P =
      (R1 + R2) + e • (a1 • Q1 + a2 • Q2) := by
  rw [hQ1, hQ2, hR1, hR2, zsmul_add, add_zsmul, add_zsmul, add_zsmul,
      ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
  abel

/-- Naive unweighted multi-signature rogue-key attack: choosing `Q2 = d2•P - Q1` cancels `Q1`
    completely, giving `Q1 + Q2 = d2•P` without knowledge of `log_P(Q1)`. -/
theorem musig_naive_rogue_key_attack {G : Type*} [AddCommGroup G]
    (P Q1 Q2 : G) (d2 : ℤ) (hrogue : Q2 = d2 • P - Q1) :
    Q1 + Q2 = d2 • P := by
  rw [hrogue]
  abel

/-- Aggregate multi-signature fork extraction: two valid aggregate signatures sharing nonce `R`
    with challenges `e1, e2` extract `(s1 - s2)•P = (e1 - e2)•Q_agg`. -/
theorem musig_fork_extract {G : Type*} [AddCommGroup G]
    (P Q_agg R : G) (s1 s2 e1 e2 : ℤ)
    (hv1 : s1 • P = R + e1 • Q_agg)
    (hv2 : s2 • P = R + e2 • Q_agg) :
    (s1 - s2) • P = (e1 - e2) • Q_agg := by
  rw [sub_zsmul, sub_zsmul]
  have hsub : s1 • P - s2 • P = (R + e1 • Q_agg) - (R + e2 • Q_agg) := by rw [hv1, hv2]
  have hl : s1 • P - s2 • P = s1 • P + -(s2 • P) := by abel
  have hr : (R + e1 • Q_agg) - (R + e2 • Q_agg) = e1 • Q_agg + -(e2 • Q_agg) := by abel
  rw [hl, hr] at hsub
  exact hsub

end B03E_2
