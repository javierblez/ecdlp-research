import Mathlib.Tactic.Ring

namespace B125G_1

/-- `SOK00` (SCIS 2000) `NIKD`, `Smart02` Pairing `ID-AKE` & `Chen-Kudla03` Escrowless `ID-AKE`:
    Exact Bidirectional Key Agreement & Master-Key Escrow Separation Theorem. -/
theorem sok00_and_smart02_pairing_id_ake
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (s hA hB : F) (G1_g : G1) (G2_g : G2),
      let S1A := smul1 (s * hA) G1_g
      let Q2B := smul2 hB G2_g
      let Q1A := smul1 hA G1_g
      let S2B := smul2 (s * hB) G2_g
      e S1A Q2B = e Q1A S2B ∧ e S1A Q2B = smulT (s * hA * hB) (e G1_g G2_g)) ∧
    (∀ (s hA hB a b : F) (G1_g : G1) (G2_g : G2),
      let P2 := smul2 s G2_g
      let Q1A := smul1 hA G1_g
      let Q1B := smul1 hB G1_g
      let S1A := smul1 (s * hA) G1_g
      let S2B := smul2 (s * hB) G2_g
      let T1A := smul1 a G1_g
      let T2B := smul2 b G2_g
      let KA := e S1A T2B + e (smul1 a Q1B) P2
      let KB := e (smul1 b Q1A) P2 + e T1A S2B
      KA = KB ∧ KA = smulT (s * (hA * b + a * hB)) (e G1_g G2_g)) ∧
    (∀ (s hA hB a b : F) (G1_g : G1) (G2_g : G2),
      let P2 := smul2 s G2_g
      let Q1A := smul1 hA G1_g
      let Q1B := smul1 hB G1_g
      let S1A := smul1 (s * hA) G1_g
      let S2B := smul2 (s * hB) G2_g
      let T1A := smul1 a G1_g
      let T2B := smul2 b G2_g
      let K_CK_A := e S1A T2B + e (smul1 a Q1B) P2 + e (smul1 a G1_g) T2B
      let K_CK_B := e (smul1 b Q1A) P2 + e T1A S2B + e T1A (smul2 b G2_g)
      K_CK_A = K_CK_B ∧
      K_CK_A = smulT (s * (hA * b + a * hB)) (e G1_g G2_g) + smulT (a * b) (e G1_g G2_g)) := by
  have hsmart : ∀ (s hA hB a b : F) (G1_g : G1) (G2_g : G2),
      e (smul1 (s * hA) G1_g) (smul2 b G2_g) + e (smul1 a (smul1 hB G1_g)) (smul2 s G2_g) =
        smulT (s * (hA * b + a * hB)) (e G1_g G2_g) ∧
      e (smul1 b (smul1 hA G1_g)) (smul2 s G2_g) + e (smul1 a G1_g) (smul2 (s * hB) G2_g) =
        smulT (s * (hA * b + a * hB)) (e G1_g G2_g) := by
    intro s hA hB a b G1_g G2_g
    constructor
    · rw [← h1_mul, he_smulL, he_smulR, he_smulL, he_smulR, ← hT_mul, ← hT_mul, ← hT_addL]
      congr 1; ring
    · rw [← h1_mul, he_smulL, he_smulR, he_smulL, he_smulR, ← hT_mul, ← hT_mul, ← hT_addL]
      congr 1; ring
  refine ⟨?_, ?_, ?_⟩
  · intro s hA hB G1_g G2_g S1A Q2B Q1A S2B
    dsimp only [S1A, Q2B, Q1A, S2B]
    have h1 : e (smul1 (s * hA) G1_g) (smul2 hB G2_g) = smulT (s * hA * hB) (e G1_g G2_g) := by
      rw [he_smulL, he_smulR, ← hT_mul]
    have h2 : e (smul1 hA G1_g) (smul2 (s * hB) G2_g) = smulT (s * hA * hB) (e G1_g G2_g) := by
      rw [he_smulL, he_smulR, ← hT_mul]; congr 1; ring
    exact ⟨h1.trans h2.symm, h1⟩
  · intro s hA hB a b G1_g G2_g P2 Q1A Q1B S1A S2B T1A T2B KA KB
    obtain ⟨hA_eq, hB_eq⟩ := hsmart s hA hB a b G1_g G2_g
    exact ⟨hA_eq.trans hB_eq.symm, hA_eq⟩
  · intro s hA hB a b G1_g G2_g P2 Q1A Q1B S1A S2B T1A T2B K_CK_A K_CK_B
    obtain ⟨hA_eq, hB_eq⟩ := hsmart s hA hB a b G1_g G2_g
    dsimp only [K_CK_A, K_CK_B, P2, Q1A, Q1B, S1A, S2B, T1A, T2B]
    have heph : e (smul1 a G1_g) (smul2 b G2_g) = smulT (a * b) (e G1_g G2_g) := by
      rw [he_smulL, he_smulR, ← hT_mul]
    rw [hA_eq, hB_eq, heph]
    exact ⟨rfl, rfl⟩

end B125G_1
