import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B117E_2

def psi661 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (25 : ℤ) • P + (6 : ℤ) • φ P

def psi661d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (25 : ℤ) • P - (6 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 661` (`661 = 25^2 + 6^2`, trace `50`, Bezout `119*50 - 9*661 = 1`)
    CM Endomorphism `[25 + 6i]`, Dual `[25 - 6i]`, Cayley-Hamilton & Canonical `E[661]` Splitting Theorem. -/
theorem j1728_split_prime_661_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi661 φ P + psi661d φ P = (50 : ℤ) • P) ∧
    (∀ P : G, psi661d φ (psi661 φ P) = (661 : ℤ) • P ∧ psi661 φ (psi661d φ P) = (661 : ℤ) • P) ∧
    (∀ P : G, psi661 φ (psi661 φ P) - (50 : ℤ) • psi661 φ P + (661 : ℤ) • P = 0) ∧
    (∀ P : G, psi661 φ P = 0 → (661 : ℤ) • P = 0) ∧
    (∀ P : G, psi661d φ P = 0 → (661 : ℤ) • P = 0) ∧
    (∀ P : G, psi661 φ P = 0 → psi661d φ P = 0 → P = 0) ∧
    (∀ P : G, (661 : ℤ) • P = 0 →
      let P1 := (119 : ℤ) • psi661d φ P
      let P2 := (119 : ℤ) • psi661 φ P
      P = P1 + P2 ∧ psi661 φ P1 = 0 ∧ psi661d φ P2 = 0 ∧
      (6 : ℤ) • φ P1 = (-25 : ℤ) • P1 ∧ (6 : ℤ) • φ P2 = (25 : ℤ) • P2) := by
  have htr : ∀ P : G, psi661 φ P + psi661d φ P = (50 : ℤ) • P := fun P => by
    unfold psi661 psi661d
    have htr_eq : (50 : ℤ) • P = (25 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi661d φ (psi661 φ P) = (661 : ℤ) • P := fun P => by
    unfold psi661d psi661
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (661 : ℤ) • P = (625 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi661 φ (psi661d φ P) = (661 : ℤ) • P := fun P => by
    unfold psi661 psi661d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (661 : ℤ) • P = (625 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi661 φ (psi661 φ P) - (50 : ℤ) • psi661 φ P + (661 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi661 φ P)
    rw [hnorm1 P] at h1
    calc psi661 φ (psi661 φ P) - (50 : ℤ) • psi661 φ P + (661 : ℤ) • P
        = (psi661 φ (psi661 φ P) + (661 : ℤ) • P) - (50 : ℤ) • psi661 φ P := by abel
      _ = (50 : ℤ) • psi661 φ P - (50 : ℤ) • psi661 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi661 φ P = 0 → (661 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi661d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi661d φ P = 0 → (661 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi661; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi661 φ P = 0 → psi661d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h661P : (661 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (50 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 119 * 50 - 9 * 661 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (119 * 50 - 9 * 661 : ℤ) • P := by congr 1
      _ = (119 : ℤ) • ((50 : ℤ) • P) - (9 : ℤ) • ((661 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h661P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h661P
  set P1 := (119 : ℤ) • psi661d φ P
  set P2 := (119 : ℤ) • psi661 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (119 * 50 : ℤ) = 1 + 9 * 661 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h661P, zsmul_zero, add_zero]
  have hk1 : psi661 φ P1 = 0 := by
    dsimp only [P1]; unfold psi661
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (25 : ℤ) 119, mul_comm (6 : ℤ) 119,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (25 : ℤ) • psi661d φ P + (6 : ℤ) • φ (psi661d φ P) = psi661 φ (psi661d φ P) := rfl
    rw [this, hnorm2 P, h661P, zsmul_zero]
  have hk2 : psi661d φ P2 = 0 := by
    dsimp only [P2]; unfold psi661d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (25 : ℤ) 119, mul_comm (6 : ℤ) 119,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (25 : ℤ) • psi661 φ P - (6 : ℤ) • φ (psi661 φ P) = psi661d φ (psi661 φ P) := rfl
    rw [this, hnorm1 P, h661P, zsmul_zero]
  have ha1 : (6 : ℤ) • φ P1 = (-25 : ℤ) • P1 := by
    unfold psi661 at hk1
    calc (6 : ℤ) • φ P1 = ((25 : ℤ) • P1 + (6 : ℤ) • φ P1) - (25 : ℤ) • P1 := by abel
      _ = 0 - (25 : ℤ) • P1 := by rw [hk1]
      _ = (-25 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (6 : ℤ) • φ P2 = (25 : ℤ) • P2 := by
    unfold psi661d at hk2
    calc (6 : ℤ) • φ P2 = (25 : ℤ) • P2 - ((25 : ℤ) • P2 - (6 : ℤ) • φ P2) := by abel
      _ = (25 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (25 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B117E_2
