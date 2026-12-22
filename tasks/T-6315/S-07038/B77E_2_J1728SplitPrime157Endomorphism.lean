import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B77E_2

def psi157 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P + (6 : ℤ) • φ P

def psi157d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P - (6 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 157` (`157 = 11^2 + 6^2`, trace `22`, Bezout `50*22 - 7*157 = 1`)
    CM Endomorphism `[11 + 6i]`, Dual `[11 - 6i]`, Cayley-Hamilton & Canonical `E[157]` Splitting Theorem. -/
theorem j1728_split_prime_157_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi157 φ P + psi157d φ P = (22 : ℤ) • P) ∧
    (∀ P : G, psi157d φ (psi157 φ P) = (157 : ℤ) • P ∧ psi157 φ (psi157d φ P) = (157 : ℤ) • P) ∧
    (∀ P : G, psi157 φ (psi157 φ P) - (22 : ℤ) • psi157 φ P + (157 : ℤ) • P = 0) ∧
    (∀ P : G, psi157 φ P = 0 → (157 : ℤ) • P = 0) ∧
    (∀ P : G, psi157d φ P = 0 → (157 : ℤ) • P = 0) ∧
    (∀ P : G, psi157 φ P = 0 → psi157d φ P = 0 → P = 0) ∧
    (∀ P : G, (157 : ℤ) • P = 0 →
      let P1 := (50 : ℤ) • psi157d φ P
      let P2 := (50 : ℤ) • psi157 φ P
      P = P1 + P2 ∧ psi157 φ P1 = 0 ∧ psi157d φ P2 = 0 ∧
      (6 : ℤ) • φ P1 = (-11 : ℤ) • P1 ∧ (6 : ℤ) • φ P2 = (11 : ℤ) • P2) := by
  have htr : ∀ P : G, psi157 φ P + psi157d φ P = (22 : ℤ) • P := fun P => by
    unfold psi157 psi157d
    have htr_eq : (22 : ℤ) • P = (11 : ℤ) • P + (11 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi157d φ (psi157 φ P) = (157 : ℤ) • P := fun P => by
    unfold psi157d psi157
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (157 : ℤ) • P = (121 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi157 φ (psi157d φ P) = (157 : ℤ) • P := fun P => by
    unfold psi157 psi157d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (157 : ℤ) • P = (121 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi157 φ (psi157 φ P) - (22 : ℤ) • psi157 φ P + (157 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi157 φ P)
    rw [hnorm1 P] at h1
    calc psi157 φ (psi157 φ P) - (22 : ℤ) • psi157 φ P + (157 : ℤ) • P
        = (psi157 φ (psi157 φ P) + (157 : ℤ) • P) - (22 : ℤ) • psi157 φ P := by abel
      _ = (22 : ℤ) • psi157 φ P - (22 : ℤ) • psi157 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi157 φ P = 0 → (157 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi157d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi157d φ P = 0 → (157 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi157; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi157 φ P = 0 → psi157d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h157P : (157 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (22 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 50 * 22 - 7 * 157 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (50 * 22 - 7 * 157 : ℤ) • P := by rw [hbez]
      _ = (50 : ℤ) • ((22 : ℤ) • P) - (7 : ℤ) • ((157 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h157P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h157P
  set P1 := (50 : ℤ) • psi157d φ P
  set P2 := (50 : ℤ) • psi157 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (50 * 22 : ℤ) = 1 + 7 * 157 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h157P, zsmul_zero, add_zero]
  have hk1 : psi157 φ P1 = 0 := by
    dsimp only [P1]; unfold psi157
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (11 : ℤ) 50, mul_comm (6 : ℤ) 50,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (11 : ℤ) • psi157d φ P + (6 : ℤ) • φ (psi157d φ P) = psi157 φ (psi157d φ P) := rfl
    rw [this, hnorm2 P, h157P, zsmul_zero]
  have hk2 : psi157d φ P2 = 0 := by
    dsimp only [P2]; unfold psi157d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (11 : ℤ) 50, mul_comm (6 : ℤ) 50,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (11 : ℤ) • psi157 φ P - (6 : ℤ) • φ (psi157 φ P) = psi157d φ (psi157 φ P) := rfl
    rw [this, hnorm1 P, h157P, zsmul_zero]
  have ha1 : (6 : ℤ) • φ P1 = (-11 : ℤ) • P1 := by
    unfold psi157 at hk1
    calc (6 : ℤ) • φ P1 = ((11 : ℤ) • P1 + (6 : ℤ) • φ P1) - (11 : ℤ) • P1 := by abel
      _ = 0 - (11 : ℤ) • P1 := by rw [hk1]
      _ = (-11 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (6 : ℤ) • φ P2 = (11 : ℤ) • P2 := by
    unfold psi157d at hk2
    calc (6 : ℤ) • φ P2 = (11 : ℤ) • P2 - ((11 : ℤ) • P2 - (6 : ℤ) • φ P2) := by abel
      _ = (11 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (11 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B77E_2
