import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B126E_2

def psi773 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P + (17 : ℤ) • φ P

def psi773d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P - (17 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 773` (`773 = 22^2 + 17^2`, trace `44`, Bezout `123*44 - 7*773 = 1`)
    CM Endomorphism `[22 + 17i]`, Dual `[22 - 17i]`, Cayley-Hamilton & Canonical `E[773]` Splitting Theorem. -/
theorem j1728_split_prime_773_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi773 φ P + psi773d φ P = (44 : ℤ) • P) ∧
    (∀ P : G, psi773d φ (psi773 φ P) = (773 : ℤ) • P ∧ psi773 φ (psi773d φ P) = (773 : ℤ) • P) ∧
    (∀ P : G, psi773 φ (psi773 φ P) - (44 : ℤ) • psi773 φ P + (773 : ℤ) • P = 0) ∧
    (∀ P : G, psi773 φ P = 0 → (773 : ℤ) • P = 0) ∧
    (∀ P : G, psi773d φ P = 0 → (773 : ℤ) • P = 0) ∧
    (∀ P : G, psi773 φ P = 0 → psi773d φ P = 0 → P = 0) ∧
    (∀ P : G, (773 : ℤ) • P = 0 →
      let P1 := (123 : ℤ) • psi773d φ P
      let P2 := (123 : ℤ) • psi773 φ P
      P = P1 + P2 ∧ psi773 φ P1 = 0 ∧ psi773d φ P2 = 0 ∧
      (17 : ℤ) • φ P1 = (-22 : ℤ) • P1 ∧ (17 : ℤ) • φ P2 = (22 : ℤ) • P2) := by
  have htr : ∀ P : G, psi773 φ P + psi773d φ P = (44 : ℤ) • P := fun P => by
    unfold psi773 psi773d
    have htr_eq : (44 : ℤ) • P = (22 : ℤ) • P + (22 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi773d φ (psi773 φ P) = (773 : ℤ) • P := fun P => by
    unfold psi773d psi773
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (773 : ℤ) • P = (484 : ℤ) • P + (289 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi773 φ (psi773d φ P) = (773 : ℤ) • P := fun P => by
    unfold psi773 psi773d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (773 : ℤ) • P = (484 : ℤ) • P + (289 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi773 φ (psi773 φ P) - (44 : ℤ) • psi773 φ P + (773 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi773 φ P)
    rw [hnorm1 P] at h1
    calc psi773 φ (psi773 φ P) - (44 : ℤ) • psi773 φ P + (773 : ℤ) • P
        = (psi773 φ (psi773 φ P) + (773 : ℤ) • P) - (44 : ℤ) • psi773 φ P := by abel
      _ = (44 : ℤ) • psi773 φ P - (44 : ℤ) • psi773 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi773 φ P = 0 → (773 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi773d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi773d φ P = 0 → (773 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi773; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi773 φ P = 0 → psi773d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h773P : (773 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (44 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 123 * 44 - 7 * 773 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (123 * 44 - 7 * 773 : ℤ) • P := by congr 1
      _ = (123 : ℤ) • ((44 : ℤ) • P) - (7 : ℤ) • ((773 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h773P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h773P
  set P1 := (123 : ℤ) • psi773d φ P
  set P2 := (123 : ℤ) • psi773 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (123 * 44 : ℤ) = 1 + 7 * 773 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h773P, zsmul_zero, add_zero]
  have hk1 : psi773 φ P1 = 0 := by
    dsimp only [P1]; unfold psi773
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 123, mul_comm (17 : ℤ) 123,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (22 : ℤ) • psi773d φ P + (17 : ℤ) • φ (psi773d φ P) = psi773 φ (psi773d φ P) := rfl
    rw [this, hnorm2 P, h773P, zsmul_zero]
  have hk2 : psi773d φ P2 = 0 := by
    dsimp only [P2]; unfold psi773d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 123, mul_comm (17 : ℤ) 123,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (22 : ℤ) • psi773 φ P - (17 : ℤ) • φ (psi773 φ P) = psi773d φ (psi773 φ P) := rfl
    rw [this, hnorm1 P, h773P, zsmul_zero]
  have ha1 : (17 : ℤ) • φ P1 = (-22 : ℤ) • P1 := by
    unfold psi773 at hk1
    calc (17 : ℤ) • φ P1 = ((22 : ℤ) • P1 + (17 : ℤ) • φ P1) - (22 : ℤ) • P1 := by abel
      _ = 0 - (22 : ℤ) • P1 := by rw [hk1]
      _ = (-22 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (17 : ℤ) • φ P2 = (22 : ℤ) • P2 := by
    unfold psi773d at hk2
    calc (17 : ℤ) • φ P2 = (22 : ℤ) • P2 - ((22 : ℤ) • P2 - (17 : ℤ) • φ P2) := by abel
      _ = (22 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (22 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B126E_2
