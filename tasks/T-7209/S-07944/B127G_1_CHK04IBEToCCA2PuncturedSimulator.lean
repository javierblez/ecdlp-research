import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B127G_1

/-- `Canetti-Halevi-Katz` (`CHK04`, EUROCRYPT 2004) `IBE`-to-`CCA2` Transform & `BB04` Punctured
    Simulator: Tampered-`vk` Residual, Honest Decryption & `α`-Free Simulator Key Extraction Theorem. -/
theorem chk04_ibe_to_cca2_punctured_simulator
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h2_addL : ∀ (a b : F) (Q : G2), smul2 (a + b) Q = smul2 a Q + smul2 b Q)
    (h2_mul : ∀ (a b : F) (Q : G2), smul2 (a * b) Q = smul2 a (smul2 b Q))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (α s r u h vk vk' : F) (G1_g : G1) (G2_g : G2) (M : GT),
      let C0 := M + smulT (s * α) (e G1_g G2_g)
      let C1 := smul1 s G1_g
      let C2 := smul1 (s * (u + vk * h)) G1_g
      let K1 := smul2 (α + r * (u + vk' * h)) G2_g
      let K2 := smul2 r G2_g
      C0 - (e C1 K1 - e C2 K2) = M + smulT (s * r * h * (vk - vk')) (e G1_g G2_g)) ∧
    (∀ (α s r u h vk : F) (G1_g : G1) (G2_g : G2) (M : GT),
      let C0 := M + smulT (s * α) (e G1_g G2_g)
      let C1 := smul1 s G1_g
      let C2 := smul1 (s * (u + vk * h)) G1_g
      let K1 := smul2 (α + r * (u + vk * h)) G2_g
      let K2 := smul2 r G2_g
      C0 - (e C1 K1 - e C2 K2) = M) ∧
    (∀ (α s r' γ h vk vk_star inv : F) (G1_g : G1) (G2_g : G2) (M : GT),
      inv * ((vk - vk_star) * h) = 1 →
      let u := γ - vk_star * h
      let G2_1 := smul2 α G2_g
      let C0 := M + smulT (s * α) (e G1_g G2_g)
      let C1 := smul1 s G1_g
      let C2 := smul1 (s * (u + vk * h)) G1_g
      let K1_sim := smul2 (-inv * γ) G2_1 + smul2 (r' * (u + vk * h)) G2_g
      let K2_sim := smul2 (-inv) G2_1 + smul2 r' G2_g
      K1_sim = smul2 (α + (-inv * α + r') * (u + vk * h)) G2_g ∧
      K2_sim = smul2 (-inv * α + r') G2_g ∧
      C0 - (e C1 K1_sim - e C2 K2_sim) = M) := by
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hres : ∀ (α s r u h vk vk' : F) (G1_g : G1) (G2_g : G2) (M : GT),
      (M + smulT (s * α) (e G1_g G2_g)) -
        (e (smul1 s G1_g) (smul2 (α + r * (u + vk' * h)) G2_g) -
         e (smul1 (s * (u + vk * h)) G1_g) (smul2 r G2_g)) =
      M + smulT (s * r * h * (vk - vk')) (e G1_g G2_g) := by
    intro α s r u h vk vk' G1_g G2_g M
    rw [he_smulL, he_smulR, he_smulL, he_smulR, ← hT_mul, ← hT_mul]
    have h1 : s * (α + r * (u + vk' * h)) = s * α + s * r * u + s * r * h * vk' := by ring
    have h2 : s * (u + vk * h) * r = s * r * u + s * r * h * vk' + s * r * h * (vk - vk') := by ring
    rw [h1, h2, hT_addL, hT_addL, hT_addL, hT_addL]
    abel
  have hhon : ∀ (α s r u h vk : F) (G1_g : G1) (G2_g : G2) (M : GT),
      (M + smulT (s * α) (e G1_g G2_g)) -
        (e (smul1 s G1_g) (smul2 (α + r * (u + vk * h)) G2_g) -
         e (smul1 (s * (u + vk * h)) G1_g) (smul2 r G2_g)) = M := by
    intro α s r u h vk G1_g G2_g M
    rw [hres, sub_self, mul_zero, hT_zeroL, add_zero]
  refine ⟨hres, ?_, ?_⟩
  · intro α s r u h vk G1_g G2_g M C0 C1 C2 K1 K2
    exact hhon α s r u h vk G1_g G2_g M
  · intro α s r' γ h vk vk_star inv G1_g G2_g M hinv u G2_1 C0 C1 C2 K1_sim K2_sim
    have hK1 : K1_sim = smul2 (α + (-inv * α + r') * (u + vk * h)) G2_g := by
      dsimp only [K1_sim, G2_1, u]
      rw [← h2_mul, ← h2_addL]
      congr 1
      calc -inv * γ * α + r' * (γ - vk_star * h + vk * h)
          = α * (1 - 1) - inv * γ * α + r' * (γ - vk_star * h + vk * h) := by ring
        _ = α * (1 - inv * ((vk - vk_star) * h)) - inv * γ * α +
            r' * (γ - vk_star * h + vk * h) := by rw [hinv]
        _ = α + (-inv * α + r') * (γ - vk_star * h + vk * h) := by ring
    have hK2 : K2_sim = smul2 (-inv * α + r') G2_g := by
      dsimp only [K2_sim, G2_1]
      rw [← h2_mul, ← h2_addL]
    refine ⟨hK1, hK2, ?_⟩
    rw [hK1, hK2]
    exact hhon α s (-inv * α + r') u h vk G1_g G2_g M

end B127G_1
