import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B119G_1

/-- `Gentry` (EUROCRYPT 2006) Tight-Security Practical Anonymous `IBE` Without Random Oracles:
    Exact Pairing Decryption, Multi-Key Randomizer Independence & Wrong-Identity Residual Theorem. -/
theorem gentry06_tight_anonymous_ibe
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addL : ∀ (a b : F) (P : G1), smul1 (a + b) P = smul1 a P + smul1 b P)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (α h id inv_id r_id s : F) (G1_g : G1) (G2_g : G2) (M : GT),
      (α - id) * inv_id = 1 →
      let H1 := smul1 h G1_g
      let H2 := smul2 h G2_g
      let h_id := smul1 ((h - r_id) * inv_id) G1_g
      let U := smul2 (s * (α - id)) G2_g
      let V := smulT s (e G1_g G2_g)
      let W := M + smulT s (e G1_g H2)
      smul1 (α - id) h_id + smul1 r_id G1_g = H1 ∧
      W - (e h_id U + smulT r_id V) = M) ∧
    (∀ (α h id inv_id r1 r2 : F) (G1_g : G1),
      let h1 := smul1 ((h - r1) * inv_id) G1_g
      let h2 := smul1 ((h - r2) * inv_id) G1_g
      h1 - h2 = smul1 ((r2 - r1) * inv_id) G1_g) ∧
    (∀ (α h id1 id2 inv2 r2 s : F) (G1_g : G1) (G2_g : G2) (M : GT),
      (α - id2) * inv2 = 1 →
      let H2 := smul2 h G2_g
      let h_id2 := smul1 ((h - r2) * inv2) G1_g
      let U1 := smul2 (s * (α - id1)) G2_g
      let V := smulT s (e G1_g G2_g)
      let W := M + smulT s (e G1_g H2)
      W - (e h_id2 U1 + smulT r2 V) =
        M + smulT (s * (h - r2) * inv2 * (id1 - id2)) (e G1_g G2_g)) := by
  have h1_zeroL : ∀ P : G1, smul1 0 P = 0 := fun P => by
    have h := h1_addL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul1 0 P) (by rw [add_zero]; exact h.symm)
  have h1_negL : ∀ (a : F) (P : G1), smul1 (-a) P = -smul1 a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left; rw [← h1_addL, neg_add_cancel, h1_zeroL]
  have h1_subL : ∀ (a b : F) (P : G1), smul1 (a - b) P = smul1 a P - smul1 b P := fun a b P => by
    rw [sub_eq_add_neg, h1_addL, h1_negL, ← sub_eq_add_neg]
  have hT_zeroL : ∀ Z : GT, smulT 0 Z = 0 := fun Z => by
    have h := hT_addL 0 0 Z; rw [add_zero] at h
    exact add_left_cancel (a := smulT 0 Z) (by rw [add_zero]; exact h.symm)
  have hT_negL : ∀ (a : F) (Z : GT), smulT (-a) Z = -smulT a Z := fun a Z => by
    apply eq_neg_of_add_eq_zero_left; rw [← hT_addL, neg_add_cancel, hT_zeroL]
  have hT_subL : ∀ (a b : F) (Z : GT), smulT (a - b) Z = smulT a Z - smulT b Z := fun a b Z => by
    rw [sub_eq_add_neg, hT_addL, hT_negL, ← sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro α h id inv_id r_id s G1_g G2_g M hinv H1 H2 h_id U V W
    have hsc1 : (α - id) * ((h - r_id) * inv_id) + r_id = h := by
      calc (α - id) * ((h - r_id) * inv_id) + r_id
          = (h - r_id) * ((α - id) * inv_id) + r_id := by ring
        _ = (h - r_id) * 1 + r_id := by rw [hinv]
        _ = h := by ring
    constructor
    · dsimp only [h_id, H1]
      rw [← h1_mul, ← h1_addL, hsc1]
    · dsimp only [W, H2, h_id, U, V]
      rw [he_smulR h G1_g G2_g, ← hT_mul s h, he_smulL, he_smulR, ← hT_mul, ← hT_mul r_id s, ← hT_addL]
      have hsc2 : (h - r_id) * inv_id * (s * (α - id)) + r_id * s = s * h := by
        calc (h - r_id) * inv_id * (s * (α - id)) + r_id * s
            = s * (h - r_id) * ((α - id) * inv_id) + r_id * s := by ring
          _ = s * (h - r_id) * 1 + r_id * s := by rw [hinv]
          _ = s * h := by ring
      rw [hsc2]; abel
  · intro α h id inv_id r1 r2 G1_g h1 h2
    dsimp only [h1, h2]
    rw [← h1_subL]; congr 1; ring
  · intro α h id1 id2 inv2 r2 s G1_g G2_g M hinv2 H2 h_id2 U1 V W
    dsimp only [W, H2, h_id2, U1, V]
    rw [he_smulR h G1_g G2_g, ← hT_mul s h, he_smulL, he_smulR, ← hT_mul, ← hT_mul r2 s, ← hT_addL]
    have hsc : s * h - ((h - r2) * inv2 * (s * (α - id1)) + r2 * s) =
        s * (h - r2) * inv2 * (id1 - id2) := by
      have hsplit : α - id1 = (α - id2) + (id2 - id1) := by ring
      calc s * h - ((h - r2) * inv2 * (s * (α - id1)) + r2 * s)
          = s * (h - r2) - (h - r2) * inv2 * (s * ((α - id2) + (id2 - id1))) := by rw [hsplit]; ring
        _ = s * (h - r2) - s * (h - r2) * ((α - id2) * inv2) -
            s * (h - r2) * inv2 * (id2 - id1) := by ring
        _ = s * (h - r2) - s * (h - r2) * 1 - s * (h - r2) * inv2 * (id2 - id1) := by rw [hinv2]
        _ = s * (h - r2) * inv2 * (id1 - id2) := by ring
    have hrearr : M + smulT (s * h) (e G1_g G2_g) -
        smulT ((h - r2) * inv2 * (s * (α - id1)) + r2 * s) (e G1_g G2_g) =
        M + (smulT (s * h) (e G1_g G2_g) -
          smulT ((h - r2) * inv2 * (s * (α - id1)) + r2 * s) (e G1_g G2_g)) := by abel
    rw [hrearr, ← hT_subL, hsc]

end B119G_1
