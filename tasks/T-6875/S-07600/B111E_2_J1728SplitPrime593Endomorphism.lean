import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B111E_2

def psi593 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (23 : ℤ) • P + (8 : ℤ) • φ P

def psi593d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (23 : ℤ) • P - (8 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 593` (`593 = 23^2 + 8^2`, trace `46`, Bezout `477*46 - 37*593 = 1`)
    CM Endomorphism `[23 + 8i]`, Dual `[23 - 8i]`, Cayley-Hamilton & Canonical `E[593]` Splitting Theorem. -/
theorem j1728_split_prime_593_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi593 φ P + psi593d φ P = (46 : ℤ) • P) ∧
    (∀ P : G, psi593d φ (psi593 φ P) = (593 : ℤ) • P ∧ psi593 φ (psi593d φ P) = (593 : ℤ) • P) ∧
    (∀ P : G, psi593 φ (psi593 φ P) - (46 : ℤ) • psi593 φ P + (593 : ℤ) • P = 0) ∧
    (∀ P : G, psi593 φ P = 0 → (593 : ℤ) • P = 0) ∧
    (∀ P : G, psi593d φ P = 0 → (593 : ℤ) • P = 0) ∧
    (∀ P : G, psi593 φ P = 0 → psi593d φ P = 0 → P = 0) ∧
    (∀ P : G, (593 : ℤ) • P = 0 →
      let P1 := (477 : ℤ) • psi593d φ P
      let P2 := (477 : ℤ) • psi593 φ P
      P = P1 + P2 ∧ psi593 φ P1 = 0 ∧ psi593d φ P2 = 0 ∧
      (8 : ℤ) • φ P1 = (-23 : ℤ) • P1 ∧ (8 : ℤ) • φ P2 = (23 : ℤ) • P2) := by
  have htr : ∀ P : G, psi593 φ P + psi593d φ P = (46 : ℤ) • P := fun P => by
    unfold psi593 psi593d
    have htr_eq : (46 : ℤ) • P = (23 : ℤ) • P + (23 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi593d φ (psi593 φ P) = (593 : ℤ) • P := fun P => by
    unfold psi593d psi593
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (593 : ℤ) • P = (529 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi593 φ (psi593d φ P) = (593 : ℤ) • P := fun P => by
    unfold psi593 psi593d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (593 : ℤ) • P = (529 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi593 φ (psi593 φ P) - (46 : ℤ) • psi593 φ P + (593 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi593 φ P)
    rw [hnorm1 P] at h1
    calc psi593 φ (psi593 φ P) - (46 : ℤ) • psi593 φ P + (593 : ℤ) • P
        = (psi593 φ (psi593 φ P) + (593 : ℤ) • P) - (46 : ℤ) • psi593 φ P := by abel
      _ = (46 : ℤ) • psi593 φ P - (46 : ℤ) • psi593 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi593 φ P = 0 → (593 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi593d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi593d φ P = 0 → (593 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi593; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi593 φ P = 0 → psi593d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h593P : (593 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (46 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 477 * 46 - 37 * 593 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (477 * 46 - 37 * 593 : ℤ) • P := by congr 1
      _ = (477 : ℤ) • ((46 : ℤ) • P) - (37 : ℤ) • ((593 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h593P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h593P
  set P1 := (477 : ℤ) • psi593d φ P
  set P2 := (477 : ℤ) • psi593 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (477 * 46 : ℤ) = 1 + 37 * 593 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h593P, zsmul_zero, add_zero]
  have hk1 : psi593 φ P1 = 0 := by
    dsimp only [P1]; unfold psi593
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (23 : ℤ) 477, mul_comm (8 : ℤ) 477,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (23 : ℤ) • psi593d φ P + (8 : ℤ) • φ (psi593d φ P) = psi593 φ (psi593d φ P) := rfl
    rw [this, hnorm2 P, h593P, zsmul_zero]
  have hk2 : psi593d φ P2 = 0 := by
    dsimp only [P2]; unfold psi593d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (23 : ℤ) 477, mul_comm (8 : ℤ) 477,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (23 : ℤ) • psi593 φ P - (8 : ℤ) • φ (psi593 φ P) = psi593d φ (psi593 φ P) := rfl
    rw [this, hnorm1 P, h593P, zsmul_zero]
  have ha1 : (8 : ℤ) • φ P1 = (-23 : ℤ) • P1 := by
    unfold psi593 at hk1
    calc (8 : ℤ) • φ P1 = ((23 : ℤ) • P1 + (8 : ℤ) • φ P1) - (23 : ℤ) • P1 := by abel
      _ = 0 - (23 : ℤ) • P1 := by rw [hk1]
      _ = (-23 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (8 : ℤ) • φ P2 = (23 : ℤ) • P2 := by
    unfold psi593d at hk2
    calc (8 : ℤ) • φ P2 = (23 : ℤ) • P2 - ((23 : ℤ) • P2 - (8 : ℤ) • φ P2) := by abel
      _ = (23 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (23 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B111E_2
