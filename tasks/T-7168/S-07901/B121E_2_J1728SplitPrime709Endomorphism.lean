import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B121E_2

def psi709 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P + (15 : ℤ) • φ P

def psi709d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P - (15 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 709` (`709 = 22^2 + 15^2`, trace `44`, Bezout `564*44 - 35*709 = 1`)
    CM Endomorphism `[22 + 15i]`, Dual `[22 - 15i]`, Cayley-Hamilton & Canonical `E[709]` Splitting Theorem. -/
theorem j1728_split_prime_709_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi709 φ P + psi709d φ P = (44 : ℤ) • P) ∧
    (∀ P : G, psi709d φ (psi709 φ P) = (709 : ℤ) • P ∧ psi709 φ (psi709d φ P) = (709 : ℤ) • P) ∧
    (∀ P : G, psi709 φ (psi709 φ P) - (44 : ℤ) • psi709 φ P + (709 : ℤ) • P = 0) ∧
    (∀ P : G, psi709 φ P = 0 → (709 : ℤ) • P = 0) ∧
    (∀ P : G, psi709d φ P = 0 → (709 : ℤ) • P = 0) ∧
    (∀ P : G, psi709 φ P = 0 → psi709d φ P = 0 → P = 0) ∧
    (∀ P : G, (709 : ℤ) • P = 0 →
      let P1 := (564 : ℤ) • psi709d φ P
      let P2 := (564 : ℤ) • psi709 φ P
      P = P1 + P2 ∧ psi709 φ P1 = 0 ∧ psi709d φ P2 = 0 ∧
      (15 : ℤ) • φ P1 = (-22 : ℤ) • P1 ∧ (15 : ℤ) • φ P2 = (22 : ℤ) • P2) := by
  have htr : ∀ P : G, psi709 φ P + psi709d φ P = (44 : ℤ) • P := fun P => by
    unfold psi709 psi709d
    have htr_eq : (44 : ℤ) • P = (22 : ℤ) • P + (22 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi709d φ (psi709 φ P) = (709 : ℤ) • P := fun P => by
    unfold psi709d psi709
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (709 : ℤ) • P = (484 : ℤ) • P + (225 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi709 φ (psi709d φ P) = (709 : ℤ) • P := fun P => by
    unfold psi709 psi709d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (709 : ℤ) • P = (484 : ℤ) • P + (225 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi709 φ (psi709 φ P) - (44 : ℤ) • psi709 φ P + (709 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi709 φ P)
    rw [hnorm1 P] at h1
    calc psi709 φ (psi709 φ P) - (44 : ℤ) • psi709 φ P + (709 : ℤ) • P
        = (psi709 φ (psi709 φ P) + (709 : ℤ) • P) - (44 : ℤ) • psi709 φ P := by abel
      _ = (44 : ℤ) • psi709 φ P - (44 : ℤ) • psi709 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi709 φ P = 0 → (709 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi709d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi709d φ P = 0 → (709 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi709; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi709 φ P = 0 → psi709d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h709P : (709 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (44 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 564 * 44 - 35 * 709 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (564 * 44 - 35 * 709 : ℤ) • P := by congr 1
      _ = (564 : ℤ) • ((44 : ℤ) • P) - (35 : ℤ) • ((709 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h709P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h709P
  set P1 := (564 : ℤ) • psi709d φ P
  set P2 := (564 : ℤ) • psi709 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (564 * 44 : ℤ) = 1 + 35 * 709 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h709P, zsmul_zero, add_zero]
  have hk1 : psi709 φ P1 = 0 := by
    dsimp only [P1]; unfold psi709
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 564, mul_comm (15 : ℤ) 564,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (22 : ℤ) • psi709d φ P + (15 : ℤ) • φ (psi709d φ P) = psi709 φ (psi709d φ P) := rfl
    rw [this, hnorm2 P, h709P, zsmul_zero]
  have hk2 : psi709d φ P2 = 0 := by
    dsimp only [P2]; unfold psi709d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 564, mul_comm (15 : ℤ) 564,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (22 : ℤ) • psi709 φ P - (15 : ℤ) • φ (psi709 φ P) = psi709d φ (psi709 φ P) := rfl
    rw [this, hnorm1 P, h709P, zsmul_zero]
  have ha1 : (15 : ℤ) • φ P1 = (-22 : ℤ) • P1 := by
    unfold psi709 at hk1
    calc (15 : ℤ) • φ P1 = ((22 : ℤ) • P1 + (15 : ℤ) • φ P1) - (22 : ℤ) • P1 := by abel
      _ = 0 - (22 : ℤ) • P1 := by rw [hk1]
      _ = (-22 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (15 : ℤ) • φ P2 = (22 : ℤ) • P2 := by
    unfold psi709d at hk2
    calc (15 : ℤ) • φ P2 = (22 : ℤ) • P2 - ((22 : ℤ) • P2 - (15 : ℤ) • φ P2) := by abel
      _ = (22 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (22 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B121E_2
