import Mathlib.Tactic.Ring
import Mathlib.Tactic.Abel

namespace B98G_2

/-- `Cramer-Shoup` (CRYPTO 1998) CCA2 Universal Hash Proof & `Twin-DH` (Cash-Kiltz-Shoup, EUROCRYPT 2008)
    Strong-DH Trapdoor Equivalence Theorem. -/
theorem cramer_shoup_cca2_and_twin_dh
    {F Gp : Type*} [CommRing F] [AddCommGroup Gp]
    (smul : F → Gp → Gp)
    (haddL : ∀ (a b : F) (P : Gp), smul (a + b) P = smul a P + smul b P)
    (haddR : ∀ (a : F) (P Q : Gp), smul a (P + Q) = smul a P + smul a Q)
    (hmul : ∀ (a b : F) (P : Gp), smul (a * b) P = smul a (smul b P)) :
    (∀ (x1 x2 y1 y2 z r α : F) (G1 G2 M : Gp),
      let C := smul x1 G1 + smul x2 G2
      let D := smul y1 G1 + smul y2 G2
      let H := smul z G1
      let U1 := smul r G1
      let U2 := smul r G2
      let E := M + smul r H
      let V := smul r C + smul (r * α) D
      smul (x1 + α * y1) U1 + smul (x2 + α * y2) U2 = V ∧
      E - smul z U1 = M) ∧
    (∀ (x1 x2 y1 y2 w r1 r2 α : F) (G1 : Gp),
      let G2 := smul w G1
      let C := smul x1 G1 + smul x2 G2
      let D := smul y1 G1 + smul y2 G2
      let U1 := smul r1 G1
      let U2 := smul r2 G2
      (smul (x1 + α * y1) U1 + smul (x2 + α * y2) U2) - (smul r1 C + smul (r1 * α) D) =
        smul ((r2 - r1) * w * (x2 + α * y2)) G1) ∧
    (∀ (x1 x2 t s : F) (G Y Z1 Z2 : Gp),
      x2 = t * x1 + s →
      smul x2 G = smul t (smul x1 G) + smul s G ∧
      ((Z1 = smul x1 Y ∧ Z2 = smul x2 Y) ↔ (Z1 = smul x1 Y ∧ Z2 = smul t Z1 + smul s Y))) := by
  have hzeroL : ∀ P : Gp, smul 0 P = 0 := fun P => by
    have h := haddL 0 0 P; rw [add_zero] at h
    exact add_left_cancel (a := smul 0 P) (by rw [add_zero]; exact h.symm)
  have hnegL : ∀ (a : F) (P : Gp), smul (-a) P = -smul a P := fun a P => by
    apply eq_neg_of_add_eq_zero_left
    rw [← haddL, neg_add_cancel, hzeroL]
  have hsubL : ∀ (a b : F) (P : Gp), smul (a - b) P = smul a P - smul b P := fun a b P => by
    rw [sub_eq_add_neg, haddL, hnegL, ← sub_eq_add_neg]
  refine ⟨?_, ?_, ?_⟩
  · intro x1 x2 y1 y2 z r α G1 G2 M C D H U1 U2 E V
    dsimp only [C, D, H, U1, U2, E, V]
    constructor
    · rw [← hmul, ← hmul, haddR, haddR, ← hmul, ← hmul, ← hmul, ← hmul]
      have hV : (smul (r * x1) G1 + smul (r * x2) G2) +
          (smul (r * α * y1) G1 + smul (r * α * y2) G2) =
          (smul (r * x1) G1 + smul (r * α * y1) G1) +
          (smul (r * x2) G2 + smul (r * α * y2) G2) := by abel
      rw [hV, ← haddL, ← haddL]
      have h1 : (x1 + α * y1) * r = r * x1 + r * α * y1 := by ring
      have h2 : (x2 + α * y2) * r = r * x2 + r * α * y2 := by ring
      rw [h1, h2]
    · rw [← hmul, ← hmul, mul_comm z r]; abel
  · intro x1 x2 y1 y2 w r1 r2 α G1 G2 C D U1 U2
    dsimp only [G2, C, D, U1, U2]
    rw [← hmul, ← hmul, ← hmul, ← haddL, haddR, haddR,
      ← hmul, ← hmul, ← hmul, ← hmul, ← hmul, ← hmul,
      ← haddL, ← haddL, ← haddL, ← hsubL]
    congr 1; ring
  · intro x1 x2 t s G Y Z1 Z2 hx2
    constructor
    · rw [hx2, haddL, hmul]
    · constructor
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h2, h1, hx2, haddL, hmul]⟩
      · rintro ⟨h1, h2⟩
        exact ⟨h1, by rw [h2, h1, hx2, haddL, hmul]⟩

end B98G_2
