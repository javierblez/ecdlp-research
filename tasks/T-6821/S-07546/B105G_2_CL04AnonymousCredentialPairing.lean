import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Finset.Range
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B105G_2

/-- `Camenisch-Lysyanskaya` (`CL04`, CRYPTO 2004) Pairing-Based Anonymous Credentials:
    Single-Attribute & `L`-Attribute Unlinkable Randomized Credential Verification Theorem. -/
theorem cl04_anonymous_credential_pairing
    {F G1 G2 GT : Type*} [CommRing F] [AddCommGroup G1] [AddCommGroup G2] [AddCommGroup GT]
    (smul1 : F → G1 → G1) (smul2 : F → G2 → G2) (smulT : F → GT → GT)
    (h1_addR : ∀ (a : F) (P1 P2 : G1), smul1 a (P1 + P2) = smul1 a P1 + smul1 a P2)
    (h1_mul : ∀ (a b : F) (P : G1), smul1 (a * b) P = smul1 a (smul1 b P))
    (hT_addL : ∀ (a b : F) (Z : GT), smulT (a + b) Z = smulT a Z + smulT b Z)
    (hT_addR : ∀ (a : F) (Z1 Z2 : GT), smulT a (Z1 + Z2) = smulT a Z1 + smulT a Z2)
    (hT_mul : ∀ (a b : F) (Z : GT), smulT (a * b) Z = smulT a (smulT b Z))
    (e : G1 → G2 → GT)
    (he_addL : ∀ (P1 P2 : G1) (Q : G2), e (P1 + P2) Q = e P1 Q + e P2 Q)
    (he_smulL : ∀ (a : F) (P : G1) (Q : G2), e (smul1 a P) Q = smulT a (e P Q))
    (he_smulR : ∀ (a : F) (P : G1) (Q : G2), e P (smul2 a Q) = smulT a (e P Q)) :
    (∀ (x y m r : F) (A : G1) (G2_g : G2),
      let X := smul2 x G2_g
      let Y := smul2 y G2_g
      let B := smul1 y A
      let C := smul1 (x + x * y * m) A
      let A' := smul1 r A
      let B' := smul1 r B
      let C' := smul1 r C
      e A' Y = e B' G2_g ∧
      e A' X + smulT m (e B' X) = e C' G2_g) ∧
    (∀ (L : ℕ) (x y r : F) (z m : ℕ → F) (A : G1) (G2_g : G2),
      let X := smul2 x G2_g
      let Y := smul2 y G2_g
      let W := fun i => smul2 (z i) G2_g
      let Ai := fun i => smul1 (z i) A
      let B := smul1 y A
      let Bi := fun i => smul1 y (Ai i)
      let C := smul1 x A + smul1 (x * y) (∑ i ∈ Finset.range L, smul1 (m i) (Ai i))
      let A' := smul1 r A
      let Ai' := fun i => smul1 r (Ai i)
      let B' := smul1 r B
      let Bi' := fun i => smul1 r (Bi i)
      let C' := smul1 r C
      (∀ i < L, e A' (W i) = e (Ai' i) G2_g) ∧
      (∀ i < L, e (Ai' i) Y = e (Bi' i) G2_g) ∧
      e A' Y = e B' G2_g ∧
      e A' X + (∑ i ∈ Finset.range L, smulT (m i) (e (Bi' i) X)) = e C' G2_g) := by
  have he_zeroL : ∀ Q : G2, e 0 Q = 0 := fun Q => by
    have h := he_addL 0 0 Q; rw [add_zero] at h
    exact add_left_cancel (a := e 0 Q) (by rw [add_zero]; exact h.symm)
  have he_sumL : ∀ (M : ℕ) (f : ℕ → G1) (Q : G2),
      e (∑ i ∈ Finset.range M, f i) Q = ∑ i ∈ Finset.range M, e (f i) Q := by
    intro M f Q
    induction M with
    | zero => simp [he_zeroL]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, he_addL, ih]
  have hT_zeroR : ∀ a : F, smulT a 0 = 0 := fun a => by
    have h := hT_addR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smulT a 0) (by rw [add_zero]; exact h.symm)
  have hT_sumR : ∀ (a : F) (M : ℕ) (g : ℕ → GT),
      smulT a (∑ i ∈ Finset.range M, g i) = ∑ i ∈ Finset.range M, smulT a (g i) := by
    intro a M g
    induction M with
    | zero => simp [hT_zeroR]
    | succ k ih => rw [Finset.sum_range_succ, Finset.sum_range_succ, hT_addR, ih]
  constructor
  · intro x y m r A G2_g X Y B C A' B' C'
    constructor
    · dsimp only [A', B', B, Y]
      rw [he_smulL, he_smulR, he_smulL, he_smulL]
    · dsimp only [A', B', C', B, C, X]
      rw [he_smulL, he_smulR, he_smulL, he_smulL, he_smulR, he_smulL, he_smulL,
        ← hT_mul r x, ← hT_mul r y, ← hT_mul (r * y) x, ← hT_mul m (r * y * x),
        ← hT_mul r (x + x * y * m), ← hT_addL]
      congr 1; ring
  · intro L x y r z m A G2_g X Y W Ai B Bi C A' Ai' B' Bi' C'
    refine ⟨?_, ?_, ?_, ?_⟩
    · intro i _
      dsimp only [A', Ai', Ai, W]
      rw [he_smulL, he_smulR, he_smulL, he_smulL]
    · intro i _
      dsimp only [Ai', Bi', Bi, Ai, Y]
      rw [he_smulL, he_smulL, he_smulR, he_smulL, he_smulL, he_smulL,
        ← hT_mul r (z i), ← hT_mul (r * z i) y, ← hT_mul r y, ← hT_mul (r * y) (z i)]
      congr 1; ring
    · dsimp only [A', B', B, Y]
      rw [he_smulL, he_smulR, he_smulL, he_smulL]
    · dsimp only [C', C]
      rw [h1_addR, he_addL, he_smulL, he_smulL, he_smulL, he_smulL, he_smulL, he_sumL, hT_sumR, hT_sumR]
      congr 1
      · dsimp only [X]
        rw [he_smulR]
      · refine Finset.sum_congr rfl fun i _ => ?_
        dsimp only [Bi', Bi, Ai, X]
        rw [he_smulL, he_smulL, he_smulL, he_smulR, he_smulL, he_smulL,
          ← hT_mul r y, ← hT_mul (r * y) (z i), ← hT_mul (r * y * z i) x, ← hT_mul (m i),
          ← hT_mul (m i) (z i), ← hT_mul (x * y), ← hT_mul r]
        congr 1; ring

end B105G_2
