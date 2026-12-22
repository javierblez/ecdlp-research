import Mathlib.Tactic.Abel
import Mathlib.Tactic.Ring

namespace B33E_2

/-- Lindell (CRYPTO 2017) & Gennaro-Goldfeder (CCS 2018) `2`-Party Threshold ECDSA
    Multiplicative-to-Additive (`MtA`) Algebraic Correctness & Signature Verification Theorem
    over ANY `AddCommGroup G`. -/
theorem lindell_gg18_threshold_ecdsa_mta {G : Type*} [AddCommGroup G]
    (G0 : G) (n x1 x2 k1 k2 ik1 ik2 γ1 γ2 α β z r q1 q2 : ℤ)
    (hord : n • G0 = 0)
    (hik1 : ik1 * k1 = 1 + q1 * n)
    (hik2 : ik2 * k2 = 1 + q2 * n)
    (hmta : α + β = k1 * x2 + k2 * x1) :
    let Q := x1 • G0 + x2 • G0
    let R := k2 • (k1 • G0)
    let sLindell := ik2 * (ik1 * (z + r * x1) + r * ik1 * x2)
    let σ1 := k1 * x1 + α
    let σ2 := k2 * x2 + β
    let δ := (k1 + k2) * (γ1 + γ2)
    (Q = (x1 + x2) • G0 ∧ R = (k1 * k2) • G0) ∧
    (sLindell • R = z • G0 + r • Q) ∧
    (σ1 + σ2 = (k1 + k2) * (x1 + x2)) ∧
    (δ • (z • G0 + r • Q) = (z * (k1 + k2) + r * (σ1 + σ2)) • ((γ1 + γ2) • G0)) := by
  dsimp only
  have hQ : x1 • G0 + x2 • G0 = (x1 + x2) • G0 := (add_zsmul G0 x1 x2).symm
  have hR : k2 • (k1 • G0) = (k1 * k2) • G0 := by rw [← mul_zsmul, mul_comm]
  have hσ : (k1 * x1 + α) + (k2 * x2 + β) = (k1 + k2) * (x1 + x2) := by
    calc (k1 * x1 + α) + (k2 * x2 + β) = k1 * x1 + k2 * x2 + (α + β) := by ring
      _ = k1 * x1 + k2 * x2 + (k1 * x2 + k2 * x1) := by rw [hmta]
      _ = (k1 + k2) * (x1 + x2) := by ring
  refine ⟨⟨hQ, hR⟩, ?_, hσ, ?_⟩
  · rw [hQ, hR, ← mul_zsmul]
    have hprod : ik2 * (ik1 * (z + r * x1) + r * ik1 * x2) * (k1 * k2) =
        (z + r * (x1 + x2)) + ((q1 + q2 + q1 * q2 * n) * (z + r * (x1 + x2))) * n := by
      have h12 : (ik1 * k1) * (ik2 * k2) = 1 + (q1 + q2 + q1 * q2 * n) * n := by
        rw [hik1, hik2]; ring
      calc ik2 * (ik1 * (z + r * x1) + r * ik1 * x2) * (k1 * k2)
          = ((ik1 * k1) * (ik2 * k2)) * (z + r * (x1 + x2)) := by ring
        _ = (1 + (q1 + q2 + q1 * q2 * n) * n) * (z + r * (x1 + x2)) := by rw [h12]
        _ = (z + r * (x1 + x2)) + ((q1 + q2 + q1 * q2 * n) * (z + r * (x1 + x2))) * n := by ring
    rw [hprod, add_zsmul, mul_zsmul, hord, zsmul_zero, add_zero, add_zsmul, mul_zsmul]
  · rw [hQ, hσ, ← mul_zsmul, ← add_zsmul, ← mul_zsmul, ← mul_zsmul]
    congr 1; ring

end B33E_2
