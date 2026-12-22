import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B88E_2

def psi281 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P + (5 : ℤ) • φ P

def psi281d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 281` (`281 = 16^2 + 5^2`, trace `32`, Bezout `202*32 - 23*281 = 1`)
    CM Endomorphism `[16 + 5i]`, Dual `[16 - 5i]`, Cayley-Hamilton & Canonical `E[281]` Splitting Theorem. -/
theorem j1728_split_prime_281_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi281 φ P + psi281d φ P = (32 : ℤ) • P) ∧
    (∀ P : G, psi281d φ (psi281 φ P) = (281 : ℤ) • P ∧ psi281 φ (psi281d φ P) = (281 : ℤ) • P) ∧
    (∀ P : G, psi281 φ (psi281 φ P) - (32 : ℤ) • psi281 φ P + (281 : ℤ) • P = 0) ∧
    (∀ P : G, psi281 φ P = 0 → (281 : ℤ) • P = 0) ∧
    (∀ P : G, psi281d φ P = 0 → (281 : ℤ) • P = 0) ∧
    (∀ P : G, psi281 φ P = 0 → psi281d φ P = 0 → P = 0) ∧
    (∀ P : G, (281 : ℤ) • P = 0 →
      let P1 := (202 : ℤ) • psi281d φ P
      let P2 := (202 : ℤ) • psi281 φ P
      P = P1 + P2 ∧ psi281 φ P1 = 0 ∧ psi281d φ P2 = 0 ∧
      (5 : ℤ) • φ P1 = (-16 : ℤ) • P1 ∧ (5 : ℤ) • φ P2 = (16 : ℤ) • P2) := by
  have htr : ∀ P : G, psi281 φ P + psi281d φ P = (32 : ℤ) • P := fun P => by
    unfold psi281 psi281d
    have htr_eq : (32 : ℤ) • P = (16 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi281d φ (psi281 φ P) = (281 : ℤ) • P := fun P => by
    unfold psi281d psi281
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (281 : ℤ) • P = (256 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi281 φ (psi281d φ P) = (281 : ℤ) • P := fun P => by
    unfold psi281 psi281d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (281 : ℤ) • P = (256 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi281 φ (psi281 φ P) - (32 : ℤ) • psi281 φ P + (281 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi281 φ P)
    rw [hnorm1 P] at h1
    calc psi281 φ (psi281 φ P) - (32 : ℤ) • psi281 φ P + (281 : ℤ) • P
        = (psi281 φ (psi281 φ P) + (281 : ℤ) • P) - (32 : ℤ) • psi281 φ P := by abel
      _ = (32 : ℤ) • psi281 φ P - (32 : ℤ) • psi281 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi281 φ P = 0 → (281 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi281d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi281d φ P = 0 → (281 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi281; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi281 φ P = 0 → psi281d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h281P : (281 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (32 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 202 * 32 - 23 * 281 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (202 * 32 - 23 * 281 : ℤ) • P := by congr 1
      _ = (202 : ℤ) • ((32 : ℤ) • P) - (23 : ℤ) • ((281 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h281P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h281P
  set P1 := (202 : ℤ) • psi281d φ P
  set P2 := (202 : ℤ) • psi281 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (202 * 32 : ℤ) = 1 + 23 * 281 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h281P, zsmul_zero, add_zero]
  have hk1 : psi281 φ P1 = 0 := by
    dsimp only [P1]; unfold psi281
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 202, mul_comm (5 : ℤ) 202,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (16 : ℤ) • psi281d φ P + (5 : ℤ) • φ (psi281d φ P) = psi281 φ (psi281d φ P) := rfl
    rw [this, hnorm2 P, h281P, zsmul_zero]
  have hk2 : psi281d φ P2 = 0 := by
    dsimp only [P2]; unfold psi281d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 202, mul_comm (5 : ℤ) 202,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (16 : ℤ) • psi281 φ P - (5 : ℤ) • φ (psi281 φ P) = psi281d φ (psi281 φ P) := rfl
    rw [this, hnorm1 P, h281P, zsmul_zero]
  have ha1 : (5 : ℤ) • φ P1 = (-16 : ℤ) • P1 := by
    unfold psi281 at hk1
    calc (5 : ℤ) • φ P1 = ((16 : ℤ) • P1 + (5 : ℤ) • φ P1) - (16 : ℤ) • P1 := by abel
      _ = 0 - (16 : ℤ) • P1 := by rw [hk1]
      _ = (-16 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (5 : ℤ) • φ P2 = (16 : ℤ) • P2 := by
    unfold psi281d at hk2
    calc (5 : ℤ) • φ P2 = (16 : ℤ) • P2 - ((16 : ℤ) • P2 - (5 : ℤ) • φ P2) := by abel
      _ = (16 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (16 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B88E_2
