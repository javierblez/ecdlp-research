import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B80E_2

def psi193 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P + (7 : ℤ) • φ P

def psi193d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 193` (`193 = 12^2 + 7^2`, trace `24`, Bezout `185*24 - 23*193 = 1`)
    CM Endomorphism `[12 + 7i]`, Dual `[12 - 7i]`, Cayley-Hamilton & Canonical `E[193]` Splitting Theorem. -/
theorem j1728_split_prime_193_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi193 φ P + psi193d φ P = (24 : ℤ) • P) ∧
    (∀ P : G, psi193d φ (psi193 φ P) = (193 : ℤ) • P ∧ psi193 φ (psi193d φ P) = (193 : ℤ) • P) ∧
    (∀ P : G, psi193 φ (psi193 φ P) - (24 : ℤ) • psi193 φ P + (193 : ℤ) • P = 0) ∧
    (∀ P : G, psi193 φ P = 0 → (193 : ℤ) • P = 0) ∧
    (∀ P : G, psi193d φ P = 0 → (193 : ℤ) • P = 0) ∧
    (∀ P : G, psi193 φ P = 0 → psi193d φ P = 0 → P = 0) ∧
    (∀ P : G, (193 : ℤ) • P = 0 →
      let P1 := (185 : ℤ) • psi193d φ P
      let P2 := (185 : ℤ) • psi193 φ P
      P = P1 + P2 ∧ psi193 φ P1 = 0 ∧ psi193d φ P2 = 0 ∧
      (7 : ℤ) • φ P1 = (-12 : ℤ) • P1 ∧ (7 : ℤ) • φ P2 = (12 : ℤ) • P2) := by
  have htr : ∀ P : G, psi193 φ P + psi193d φ P = (24 : ℤ) • P := fun P => by
    unfold psi193 psi193d
    have htr_eq : (24 : ℤ) • P = (12 : ℤ) • P + (12 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi193d φ (psi193 φ P) = (193 : ℤ) • P := fun P => by
    unfold psi193d psi193
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (193 : ℤ) • P = (144 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi193 φ (psi193d φ P) = (193 : ℤ) • P := fun P => by
    unfold psi193 psi193d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (193 : ℤ) • P = (144 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi193 φ (psi193 φ P) - (24 : ℤ) • psi193 φ P + (193 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi193 φ P)
    rw [hnorm1 P] at h1
    calc psi193 φ (psi193 φ P) - (24 : ℤ) • psi193 φ P + (193 : ℤ) • P
        = (psi193 φ (psi193 φ P) + (193 : ℤ) • P) - (24 : ℤ) • psi193 φ P := by abel
      _ = (24 : ℤ) • psi193 φ P - (24 : ℤ) • psi193 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi193 φ P = 0 → (193 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi193d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi193d φ P = 0 → (193 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi193; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi193 φ P = 0 → psi193d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h193P : (193 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (24 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 185 * 24 - 23 * 193 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (185 * 24 - 23 * 193 : ℤ) • P := by rw [hbez]
      _ = (185 : ℤ) • ((24 : ℤ) • P) - (23 : ℤ) • ((193 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h193P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h193P
  set P1 := (185 : ℤ) • psi193d φ P
  set P2 := (185 : ℤ) • psi193 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (185 * 24 : ℤ) = 1 + 23 * 193 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h193P, zsmul_zero, add_zero]
  have hk1 : psi193 φ P1 = 0 := by
    dsimp only [P1]; unfold psi193
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (12 : ℤ) 185, mul_comm (7 : ℤ) 185,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (12 : ℤ) • psi193d φ P + (7 : ℤ) • φ (psi193d φ P) = psi193 φ (psi193d φ P) := rfl
    rw [this, hnorm2 P, h193P, zsmul_zero]
  have hk2 : psi193d φ P2 = 0 := by
    dsimp only [P2]; unfold psi193d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (12 : ℤ) 185, mul_comm (7 : ℤ) 185,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (12 : ℤ) • psi193 φ P - (7 : ℤ) • φ (psi193 φ P) = psi193d φ (psi193 φ P) := rfl
    rw [this, hnorm1 P, h193P, zsmul_zero]
  have ha1 : (7 : ℤ) • φ P1 = (-12 : ℤ) • P1 := by
    unfold psi193 at hk1
    calc (7 : ℤ) • φ P1 = ((12 : ℤ) • P1 + (7 : ℤ) • φ P1) - (12 : ℤ) • P1 := by abel
      _ = 0 - (12 : ℤ) • P1 := by rw [hk1]
      _ = (-12 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (7 : ℤ) • φ P2 = (12 : ℤ) • P2 := by
    unfold psi193d at hk2
    calc (7 : ℤ) • φ P2 = (12 : ℤ) • P2 - ((12 : ℤ) • P2 - (7 : ℤ) • φ P2) := by abel
      _ = (12 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (12 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B80E_2
