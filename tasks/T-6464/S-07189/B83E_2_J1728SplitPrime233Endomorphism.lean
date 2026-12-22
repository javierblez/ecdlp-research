import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B83E_2

def psi233 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + (8 : ℤ) • φ P

def psi233d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (8 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 233` (`233 = 13^2 + 8^2`, trace `26`, Bezout `9*26 - 1*233 = 1`)
    CM Endomorphism `[13 + 8i]`, Dual `[13 - 8i]`, Cayley-Hamilton & Canonical `E[233]` Splitting Theorem. -/
theorem j1728_split_prime_233_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi233 φ P + psi233d φ P = (26 : ℤ) • P) ∧
    (∀ P : G, psi233d φ (psi233 φ P) = (233 : ℤ) • P ∧ psi233 φ (psi233d φ P) = (233 : ℤ) • P) ∧
    (∀ P : G, psi233 φ (psi233 φ P) - (26 : ℤ) • psi233 φ P + (233 : ℤ) • P = 0) ∧
    (∀ P : G, psi233 φ P = 0 → (233 : ℤ) • P = 0) ∧
    (∀ P : G, psi233d φ P = 0 → (233 : ℤ) • P = 0) ∧
    (∀ P : G, psi233 φ P = 0 → psi233d φ P = 0 → P = 0) ∧
    (∀ P : G, (233 : ℤ) • P = 0 →
      let P1 := (9 : ℤ) • psi233d φ P
      let P2 := (9 : ℤ) • psi233 φ P
      P = P1 + P2 ∧ psi233 φ P1 = 0 ∧ psi233d φ P2 = 0 ∧
      (8 : ℤ) • φ P1 = (-13 : ℤ) • P1 ∧ (8 : ℤ) • φ P2 = (13 : ℤ) • P2) := by
  have htr : ∀ P : G, psi233 φ P + psi233d φ P = (26 : ℤ) • P := fun P => by
    unfold psi233 psi233d
    have htr_eq : (26 : ℤ) • P = (13 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi233d φ (psi233 φ P) = (233 : ℤ) • P := fun P => by
    unfold psi233d psi233
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (233 : ℤ) • P = (169 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi233 φ (psi233d φ P) = (233 : ℤ) • P := fun P => by
    unfold psi233 psi233d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (233 : ℤ) • P = (169 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi233 φ (psi233 φ P) - (26 : ℤ) • psi233 φ P + (233 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi233 φ P)
    rw [hnorm1 P] at h1
    calc psi233 φ (psi233 φ P) - (26 : ℤ) • psi233 φ P + (233 : ℤ) • P
        = (psi233 φ (psi233 φ P) + (233 : ℤ) • P) - (26 : ℤ) • psi233 φ P := by abel
      _ = (26 : ℤ) • psi233 φ P - (26 : ℤ) • psi233 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi233 φ P = 0 → (233 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi233d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi233d φ P = 0 → (233 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi233; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi233 φ P = 0 → psi233d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h233P : (233 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (26 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 9 * 26 - 1 * 233 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (9 * 26 - 1 * 233 : ℤ) • P := by congr 1
      _ = (9 : ℤ) • ((26 : ℤ) • P) - (1 : ℤ) • ((233 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h233P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h233P
  set P1 := (9 : ℤ) • psi233d φ P
  set P2 := (9 : ℤ) • psi233 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (9 * 26 : ℤ) = 1 + 1 * 233 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h233P, zsmul_zero, add_zero]
  have hk1 : psi233 φ P1 = 0 := by
    dsimp only [P1]; unfold psi233
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 9, mul_comm (8 : ℤ) 9,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (13 : ℤ) • psi233d φ P + (8 : ℤ) • φ (psi233d φ P) = psi233 φ (psi233d φ P) := rfl
    rw [this, hnorm2 P, h233P, zsmul_zero]
  have hk2 : psi233d φ P2 = 0 := by
    dsimp only [P2]; unfold psi233d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 9, mul_comm (8 : ℤ) 9,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (13 : ℤ) • psi233 φ P - (8 : ℤ) • φ (psi233 φ P) = psi233d φ (psi233 φ P) := rfl
    rw [this, hnorm1 P, h233P, zsmul_zero]
  have ha1 : (8 : ℤ) • φ P1 = (-13 : ℤ) • P1 := by
    unfold psi233 at hk1
    calc (8 : ℤ) • φ P1 = ((13 : ℤ) • P1 + (8 : ℤ) • φ P1) - (13 : ℤ) • P1 := by abel
      _ = 0 - (13 : ℤ) • P1 := by rw [hk1]
      _ = (-13 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (8 : ℤ) • φ P2 = (13 : ℤ) • P2 := by
    unfold psi233d at hk2
    calc (8 : ℤ) • φ P2 = (13 : ℤ) • P2 - ((13 : ℤ) • P2 - (8 : ℤ) • φ P2) := by abel
      _ = (13 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (13 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B83E_2
