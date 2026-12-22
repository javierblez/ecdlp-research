import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B93F_2

def psi709 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (28 : ℤ) • P + (3 : ℤ) • φ P

def psi709d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (25 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 709` (`709 = 28^2 - 28*3 + 3^2`, trace `53`, Bezout `602*53 - 45*709 = 1`)
    CM Endomorphism `[28 + 3ω]`, Dual `[25 - 3ω]`, Cayley-Hamilton & Canonical `E[709]` Splitting Theorem. -/
theorem j0_split_prime_709_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi709 φ P + psi709d φ P = (53 : ℤ) • P) ∧
    (∀ P : G, psi709d φ (psi709 φ P) = (709 : ℤ) • P ∧ psi709 φ (psi709d φ P) = (709 : ℤ) • P) ∧
    (∀ P : G, psi709 φ (psi709 φ P) - (53 : ℤ) • psi709 φ P + (709 : ℤ) • P = 0) ∧
    (∀ P : G, psi709 φ P = 0 → (709 : ℤ) • P = 0) ∧
    (∀ P : G, psi709d φ P = 0 → (709 : ℤ) • P = 0) ∧
    (∀ P : G, psi709 φ P = 0 → psi709d φ P = 0 → P = 0) ∧
    (∀ P : G, (709 : ℤ) • P = 0 →
      let P1 := (602 : ℤ) • psi709d φ P
      let P2 := (602 : ℤ) • psi709 φ P
      P = P1 + P2 ∧ psi709 φ P1 = 0 ∧ psi709d φ P2 = 0 ∧
      (3 : ℤ) • φ P1 = (-28 : ℤ) • P1 ∧ (3 : ℤ) • φ P2 = (25 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi709 φ P + psi709d φ P = (53 : ℤ) • P := fun P => by
    unfold psi709 psi709d
    have htr_eq : (53 : ℤ) • P = (28 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi709d φ (psi709 φ P) = (709 : ℤ) • P := fun P => by
    unfold psi709d psi709
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (709 : ℤ) • P = (700 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (84 : ℤ) • φ P = (75 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi709 φ (psi709d φ P) = (709 : ℤ) • P := fun P => by
    unfold psi709 psi709d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (709 : ℤ) • P = (700 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (84 : ℤ) • φ P = (75 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi709 φ (psi709 φ P) - (53 : ℤ) • psi709 φ P + (709 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi709 φ P)
    rw [hnorm1 P] at h1
    calc psi709 φ (psi709 φ P) - (53 : ℤ) • psi709 φ P + (709 : ℤ) • P
        = (psi709 φ (psi709 φ P) + (709 : ℤ) • P) - (53 : ℤ) • psi709 φ P := by abel
      _ = (53 : ℤ) • psi709 φ P - (53 : ℤ) • psi709 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi709 φ P = 0 → (709 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi709d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi709d φ P = 0 → (709 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi709; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi709 φ P = 0 → psi709d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h709P : (709 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (53 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 602 * 53 - 45 * 709 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (602 * 53 - 45 * 709 : ℤ) • P := by congr 1
      _ = (602 : ℤ) • ((53 : ℤ) • P) - (45 : ℤ) • ((709 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h709P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h709P
  set P1 := (602 : ℤ) • psi709d φ P
  set P2 := (602 : ℤ) • psi709 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (602 * 53 : ℤ) = 1 + 45 * 709 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h709P, zsmul_zero, add_zero]
  have hk1 : psi709 φ P1 = 0 := by
    dsimp only [P1]; unfold psi709
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (28 : ℤ) 602, mul_comm (3 : ℤ) 602,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (28 : ℤ) • psi709d φ P + (3 : ℤ) • φ (psi709d φ P) = psi709 φ (psi709d φ P) := rfl
    rw [this, hnorm2 P, h709P, zsmul_zero]
  have hk2 : psi709d φ P2 = 0 := by
    dsimp only [P2]; unfold psi709d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (25 : ℤ) 602, mul_comm (3 : ℤ) 602,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (25 : ℤ) • psi709 φ P - (3 : ℤ) • φ (psi709 φ P) = psi709d φ (psi709 φ P) := rfl
    rw [this, hnorm1 P, h709P, zsmul_zero]
  have ha1 : (3 : ℤ) • φ P1 = (-28 : ℤ) • P1 := by
    unfold psi709 at hk1
    calc (3 : ℤ) • φ P1 = ((28 : ℤ) • P1 + (3 : ℤ) • φ P1) - (28 : ℤ) • P1 := by abel
      _ = 0 - (28 : ℤ) • P1 := by rw [hk1]
      _ = (-28 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (3 : ℤ) • φ P2 = (25 : ℤ) • P2 := by
    unfold psi709d at hk2
    calc (3 : ℤ) • φ P2 = (25 : ℤ) • P2 - ((25 : ℤ) • P2 - (3 : ℤ) • φ P2) := by abel
      _ = (25 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (25 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B93F_2
