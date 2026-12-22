import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Algebra.Ring.Divisibility.Basic
import Mathlib.RingTheory.Coprime.Basic
import Mathlib.Tactic.Ring

namespace B46G_1

/-- Pohlig-Hellman (1978) 3-Factor Coprime Chinese Remainder Theorem (`CRT`) ECDLP Reduction,
    Subgroup Projection & Unique Reconstruction Theorem over ANY `AddCommGroup G`. -/
theorem pohlig_hellman_3factor_crt_reduction
    {G : Type*} [AddCommGroup G]
    (m1 m2 m3 k : ℤ) (P Q : G)
    (h12 : IsCoprime m1 m2) (h13 : IsCoprime m1 m3) (h23 : IsCoprime m2 m3)
    (hord : (m1 * m2 * m3) • P = 0) (hQ : Q = k • P) :
    let P1 := (m2 * m3) • P; let Q1 := (m2 * m3) • Q
    let P2 := (m1 * m3) • P; let Q2 := (m1 * m3) • Q
    let P3 := (m1 * m2) • P; let Q3 := (m1 * m2) • Q
    (m1 • P1 = 0 ∧ m2 • P2 = 0 ∧ m3 • P3 = 0 ∧ Q1 = k • P1 ∧ Q2 = k • P2 ∧ Q3 = k • P3) ∧
    (∀ k1 k2 k3 : ℤ, m1 ∣ (k - k1) → m2 ∣ (k - k2) → m3 ∣ (k - k3) →
      ∃ k_rec : ℤ,
        m1 ∣ (k_rec - k1) ∧ m2 ∣ (k_rec - k2) ∧ m3 ∣ (k_rec - k3) ∧
        (m1 * m2 * m3) ∣ (k_rec - k) ∧ k_rec • P = Q) ∧
    (∀ ka kb : ℤ, m1 ∣ (ka - kb) → m2 ∣ (ka - kb) → m3 ∣ (ka - kb) → (m1 * m2 * m3) ∣ (ka - kb)) := by
  dsimp only
  have h1_23 : IsCoprime m1 (m2 * m3) := h12.mul_right h13
  have h2_13 : IsCoprime m2 (m1 * m3) := h12.symm.mul_right h23
  have h3_12 : IsCoprime m3 (m1 * m2) := h13.symm.mul_right h23.symm
  have huniq : ∀ d : ℤ, m1 ∣ d → m2 ∣ d → m3 ∣ d → (m1 * m2 * m3) ∣ d := by
    intro d hd1 hd2 hd3
    have h12d : (m1 * m2) ∣ d := h12.mul_dvd hd1 hd2
    exact h3_12.symm.mul_dvd h12d hd3
  refine ⟨?_, ?_, fun ka kb h1 h2 h3 => huniq (ka - kb) h1 h2 h3⟩
  · refine ⟨?_, ?_, ?_, ?_, ?_, ?_⟩
    · rw [← mul_zsmul, show m1 * (m2 * m3) = m1 * m2 * m3 by ring, hord]
    · rw [← mul_zsmul, show m2 * (m1 * m3) = m1 * m2 * m3 by ring, hord]
    · rw [← mul_zsmul, show m3 * (m1 * m2) = m1 * m2 * m3 by ring, hord]
    · rw [hQ, ← mul_zsmul, ← mul_zsmul, mul_comm (m2 * m3) k]
    · rw [hQ, ← mul_zsmul, ← mul_zsmul, mul_comm (m1 * m3) k]
    · rw [hQ, ← mul_zsmul, ← mul_zsmul, mul_comm (m1 * m2) k]
  · intro k1 k2 k3 hk1 hk2 hk3
    rcases h1_23 with ⟨u1, v1, huv1⟩
    rcases h2_13 with ⟨u2, v2, huv2⟩
    rcases h3_12 with ⟨u3, v3, huv3⟩
    let k_rec : ℤ := k1 * (v1 * (m2 * m3)) + k2 * (v2 * (m1 * m3)) + k3 * (v3 * (m1 * m2))
    have hm1 : m1 ∣ (k_rec - k1) := by
      refine ⟨-k1 * u1 + k2 * v2 * m3 + k3 * v3 * m2, ?_⟩
      have h1 : v1 * (m2 * m3) - 1 = -(u1 * m1) := by
        calc v1 * (m2 * m3) - 1 = (u1 * m1 + v1 * (m2 * m3)) - 1 - u1 * m1 := by ring
          _ = 1 - 1 - u1 * m1 := by rw [huv1]
          _ = -(u1 * m1) := by ring
      dsimp only [k_rec]
      calc k1 * (v1 * (m2 * m3)) + k2 * (v2 * (m1 * m3)) + k3 * (v3 * (m1 * m2)) - k1
          = k1 * (v1 * (m2 * m3) - 1) + m1 * (k2 * v2 * m3 + k3 * v3 * m2) := by ring
        _ = k1 * (-(u1 * m1)) + m1 * (k2 * v2 * m3 + k3 * v3 * m2) := by rw [h1]
        _ = m1 * (-k1 * u1 + k2 * v2 * m3 + k3 * v3 * m2) := by ring
    have hm2 : m2 ∣ (k_rec - k2) := by
      refine ⟨-k2 * u2 + k1 * v1 * m3 + k3 * v3 * m1, ?_⟩
      have h2 : v2 * (m1 * m3) - 1 = -(u2 * m2) := by
        calc v2 * (m1 * m3) - 1 = (u2 * m2 + v2 * (m1 * m3)) - 1 - u2 * m2 := by ring
          _ = 1 - 1 - u2 * m2 := by rw [huv2]
          _ = -(u2 * m2) := by ring
      dsimp only [k_rec]
      calc k1 * (v1 * (m2 * m3)) + k2 * (v2 * (m1 * m3)) + k3 * (v3 * (m1 * m2)) - k2
          = k2 * (v2 * (m1 * m3) - 1) + m2 * (k1 * v1 * m3 + k3 * v3 * m1) := by ring
        _ = k2 * (-(u2 * m2)) + m2 * (k1 * v1 * m3 + k3 * v3 * m1) := by rw [h2]
        _ = m2 * (-k2 * u2 + k1 * v1 * m3 + k3 * v3 * m1) := by ring
    have hm3 : m3 ∣ (k_rec - k3) := by
      refine ⟨-k3 * u3 + k1 * v1 * m2 + k2 * v2 * m1, ?_⟩
      have h3 : v3 * (m1 * m2) - 1 = -(u3 * m3) := by
        calc v3 * (m1 * m2) - 1 = (u3 * m3 + v3 * (m1 * m2)) - 1 - u3 * m3 := by ring
          _ = 1 - 1 - u3 * m3 := by rw [huv3]
          _ = -(u3 * m3) := by ring
      dsimp only [k_rec]
      calc k1 * (v1 * (m2 * m3)) + k2 * (v2 * (m1 * m3)) + k3 * (v3 * (m1 * m2)) - k3
          = k3 * (v3 * (m1 * m2) - 1) + m3 * (k1 * v1 * m2 + k2 * v2 * m1) := by ring
        _ = k3 * (-(u3 * m3)) + m3 * (k1 * v1 * m2 + k2 * v2 * m1) := by rw [h3]
        _ = m3 * (-k3 * u3 + k1 * v1 * m2 + k2 * v2 * m1) := by ring
    have hdiff1 : m1 ∣ (k_rec - k) := by
      have : k_rec - k = (k_rec - k1) - (k - k1) := by ring
      rw [this]; exact dvd_sub hm1 hk1
    have hdiff2 : m2 ∣ (k_rec - k) := by
      have : k_rec - k = (k_rec - k2) - (k - k2) := by ring
      rw [this]; exact dvd_sub hm2 hk2
    have hdiff3 : m3 ∣ (k_rec - k) := by
      have : k_rec - k = (k_rec - k3) - (k - k3) := by ring
      rw [this]; exact dvd_sub hm3 hk3
    have hN : (m1 * m2 * m3) ∣ (k_rec - k) := huniq (k_rec - k) hdiff1 hdiff2 hdiff3
    refine ⟨k_rec, hm1, hm2, hm3, hN, ?_⟩
    rcases hN with ⟨t, ht⟩
    have hkeq : k_rec = k + t * (m1 * m2 * m3) := by
      calc k_rec = (k_rec - k) + k := by ring
        _ = (m1 * m2 * m3) * t + k := by rw [ht]
        _ = k + t * (m1 * m2 * m3) := by ring
    rw [hkeq, add_zsmul, mul_zsmul, hord, zsmul_zero, add_zero, hQ]

end B46G_1
