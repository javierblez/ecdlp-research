import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B100G_2

/-- IETF CFRG Elliptic-Curve PAKE Algebra (`SPAKE2` RFC 9382, `SPAKE2+` RFC 9383, `CPace` RFC 9497):
    Symmetric Agreement, Mismatch Deviation, Augmented Verifier Completeness & Cofactor Annihilation Theorem. -/
theorem spake2_and_cpace_pake_algebra
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (w x y : F) (G M N : Gp),
      let pA := smul x G + smul w M
      let pB := smul y G + smul w N
      let KA := smul x (pB - smul w N)
      let KB := smul y (pA - smul w M)
      KA = smul (x * y) G ∧ KB = smul (x * y) G ∧ KA = KB) ∧
    (∀ (wA wB x y : F) (G M N : Gp),
      let pA := smul x G + smul wA M
      let pB := smul y G + smul wB N
      let KA := smul x (pB - smul wA N)
      let KB := smul y (pA - smul wB M)
      KA - KB = smul (x * (wB - wA)) N + smul (y * (wB - wA)) M) ∧
    (∀ (w0 w1 x y : F) (G M N : Gp),
      let L := smul w1 G
      let shareP := smul x G + smul w0 M
      let shareV := smul y G + smul w0 N
      let ZP := smul x (shareV - smul w0 N)
      let VP := smul w1 (shareV - smul w0 N)
      let ZV := smul y (shareP - smul w0 M)
      let VV := smul y L
      ZP = ZV ∧ VP = VV ∧ ZP = smul (x * y) G ∧ VP = smul (y * w1) G) ∧
    (∀ (h ya yb : F) (H_pw T : Gp),
      smul h T = 0 →
      let G_pw := smul h H_pw
      let YA := smul ya G_pw
      let YB := smul yb G_pw
      smul ya YB = smul yb YA ∧
      smul ya YB = smul (ya * yb * h) H_pw ∧
      smul h (smul ya (YB + T)) = smul (h * ya * yb) G_pw) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hzeroR : ∀ a : F, smul a 0 = 0 := fun a => by
    have h := haddR a 0 0; rw [add_zero] at h
    exact add_left_cancel (a := smul a 0) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddL, neg_add_cancel, hzeroL]
  have hnegR : ∀ (a : F) (P : Gp), smul a (-P) = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddR, neg_add_cancel, hzeroR]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  have hsubR : ∀ (a : F) (P Q : Gp), smul a (P - Q) = smul a P - smul a Q := fun a P Q => by
    rw [sub_eq_add_neg, haddR, hnegR, ← sub_eq_add_neg]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro w x y G M N pA pB KA KB
    have hKA : KA = smul (x * y) G := by
      dsimp only [KA, pB]
      rw [add_sub_cancel_right, ← hmul]
    have hKB : KB = smul (x * y) G := by
      dsimp only [KB, pA]
      rw [add_sub_cancel_right, ← hmul, mul_comm]
    exact ⟨hKA, hKB, hKA.trans hKB.symm⟩
  · intro wA wB x y G M N pA pB KA KB
    dsimp only [KA, KB, pA, pB]
    rw [hsubR, hsubR, haddR, haddR, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul]
    have hxy : y * x = x * y := mul_comm y x
    rw [hxy]
    have hN : x * (wB - wA) = x * wB - x * wA := by ring
    have hM : y * (wB - wA) = y * wB - y * wA := by ring
    rw [hN, hM, hsubL, hsubL]
    abel
  · intro w0 w1 x y G M N L shareP shareV ZP VP ZV VV
    have hZP : ZP = smul (x * y) G := by
      dsimp only [ZP, shareV]; rw [add_sub_cancel_right, ← hmul]
    have hZV : ZV = smul (x * y) G := by
      dsimp only [ZV, shareP]; rw [add_sub_cancel_right, ← hmul, mul_comm]
    have hVP : VP = smul (y * w1) G := by
      dsimp only [VP, shareV]; rw [add_sub_cancel_right, ← hmul, mul_comm]
    have hVV : VV = smul (y * w1) G := by
      dsimp only [VV, L]; rw [← hmul]
    exact ⟨hZP.trans hZV.symm, hVP.trans hVV.symm, hZP, hVP⟩
  · intro h ya yb H_pw T hT G_pw YA YB
    refine ⟨?_, ?_, ?_⟩
    · dsimp only [YA, YB]; rw [← hmul ya yb G_pw, ← hmul yb ya G_pw, mul_comm]
    · dsimp only [YB, G_pw]; rw [← hmul, ← hmul]
    · dsimp only [YB]
      rw [haddR, haddR, ← hmul h ya (smul yb G_pw), ← hmul (h * ya) yb G_pw, ← hmul h ya T,
        mul_comm h ya, hmul ya h T, hT, hzeroR, add_zero]

end B100G_2
