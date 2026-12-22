import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B81E_2

def psi197 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P + (1 : ℤ) • φ P

def psi197d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P - (1 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 197` (`197 = 14^2 + 1^2`, trace `28`, Bezout `190*28 - 27*197 = 1`)
    CM Endomorphism `[14 + 1i]`, Dual `[14 - 1i]`, Cayley-Hamilton & Canonical `E[197]` Splitting Theorem. -/
theorem j1728_split_prime_197_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi197 φ P + psi197d φ P = (28 : ℤ) • P) ∧
    (∀ P : G, psi197d φ (psi197 φ P) = (197 : ℤ) • P ∧ psi197 φ (psi197d φ P) = (197 : ℤ) • P) ∧
    (∀ P : G, psi197 φ (psi197 φ P) - (28 : ℤ) • psi197 φ P + (197 : ℤ) • P = 0) ∧
    (∀ P : G, psi197 φ P = 0 → (197 : ℤ) • P = 0) ∧
    (∀ P : G, psi197d φ P = 0 → (197 : ℤ) • P = 0) ∧
    (∀ P : G, psi197 φ P = 0 → psi197d φ P = 0 → P = 0) ∧
    (∀ P : G, (197 : ℤ) • P = 0 →
      let P1 := (190 : ℤ) • psi197d φ P
      let P2 := (190 : ℤ) • psi197 φ P
      P = P1 + P2 ∧ psi197 φ P1 = 0 ∧ psi197d φ P2 = 0 ∧
      (1 : ℤ) • φ P1 = (-14 : ℤ) • P1 ∧ (1 : ℤ) • φ P2 = (14 : ℤ) • P2) := by
  have htr : ∀ P : G, psi197 φ P + psi197d φ P = (28 : ℤ) • P := fun P => by
    unfold psi197 psi197d
    have htr_eq : (28 : ℤ) • P = (14 : ℤ) • P + (14 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi197d φ (psi197 φ P) = (197 : ℤ) • P := fun P => by
    unfold psi197d psi197
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (197 : ℤ) • P = (196 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi197 φ (psi197d φ P) = (197 : ℤ) • P := fun P => by
    unfold psi197 psi197d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (197 : ℤ) • P = (196 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi197 φ (psi197 φ P) - (28 : ℤ) • psi197 φ P + (197 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi197 φ P)
    rw [hnorm1 P] at h1
    calc psi197 φ (psi197 φ P) - (28 : ℤ) • psi197 φ P + (197 : ℤ) • P
        = (psi197 φ (psi197 φ P) + (197 : ℤ) • P) - (28 : ℤ) • psi197 φ P := by abel
      _ = (28 : ℤ) • psi197 φ P - (28 : ℤ) • psi197 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi197 φ P = 0 → (197 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi197d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi197d φ P = 0 → (197 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi197; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi197 φ P = 0 → psi197d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h197P : (197 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (28 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 190 * 28 - 27 * 197 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (190 * 28 - 27 * 197 : ℤ) • P := by rw [hbez]
      _ = (190 : ℤ) • ((28 : ℤ) • P) - (27 : ℤ) • ((197 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h197P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h197P
  set P1 := (190 : ℤ) • psi197d φ P
  set P2 := (190 : ℤ) • psi197 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (190 * 28 : ℤ) = 1 + 27 * 197 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h197P, zsmul_zero, add_zero]
  have hk1 : psi197 φ P1 = 0 := by
    dsimp only [P1]; unfold psi197
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (14 : ℤ) 190, mul_comm (1 : ℤ) 190,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (14 : ℤ) • psi197d φ P + (1 : ℤ) • φ (psi197d φ P) = psi197 φ (psi197d φ P) := rfl
    rw [this, hnorm2 P, h197P, zsmul_zero]
  have hk2 : psi197d φ P2 = 0 := by
    dsimp only [P2]; unfold psi197d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (14 : ℤ) 190, mul_comm (1 : ℤ) 190,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (14 : ℤ) • psi197 φ P - (1 : ℤ) • φ (psi197 φ P) = psi197d φ (psi197 φ P) := rfl
    rw [this, hnorm1 P, h197P, zsmul_zero]
  have ha1 : (1 : ℤ) • φ P1 = (-14 : ℤ) • P1 := by
    unfold psi197 at hk1
    calc (1 : ℤ) • φ P1 = ((14 : ℤ) • P1 + (1 : ℤ) • φ P1) - (14 : ℤ) • P1 := by abel
      _ = 0 - (14 : ℤ) • P1 := by rw [hk1]
      _ = (-14 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (1 : ℤ) • φ P2 = (14 : ℤ) • P2 := by
    unfold psi197d at hk2
    calc (1 : ℤ) • φ P2 = (14 : ℤ) • P2 - ((14 : ℤ) • P2 - (1 : ℤ) • φ P2) := by abel
      _ = (14 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (14 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B81E_2
