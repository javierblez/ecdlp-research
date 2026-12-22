import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B75E_2

def psi137 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P + (4 : ℤ) • φ P

def psi137d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P - (4 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 137` (`137 = 11^2 + 4^2`, trace `22`, Bezout `81*22 - 13*137 = 1`)
    CM Endomorphism `[11 + 4i]`, Dual `[11 - 4i]`, Cayley-Hamilton & Canonical `E[137]` Splitting Theorem. -/
theorem j1728_split_prime_137_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi137 φ P + psi137d φ P = (22 : ℤ) • P) ∧
    (∀ P : G, psi137d φ (psi137 φ P) = (137 : ℤ) • P ∧ psi137 φ (psi137d φ P) = (137 : ℤ) • P) ∧
    (∀ P : G, psi137 φ (psi137 φ P) - (22 : ℤ) • psi137 φ P + (137 : ℤ) • P = 0) ∧
    (∀ P : G, psi137 φ P = 0 → (137 : ℤ) • P = 0) ∧
    (∀ P : G, psi137d φ P = 0 → (137 : ℤ) • P = 0) ∧
    (∀ P : G, psi137 φ P = 0 → psi137d φ P = 0 → P = 0) ∧
    (∀ P : G, (137 : ℤ) • P = 0 →
      let P1 := (81 : ℤ) • psi137d φ P
      let P2 := (81 : ℤ) • psi137 φ P
      P = P1 + P2 ∧ psi137 φ P1 = 0 ∧ psi137d φ P2 = 0 ∧
      (4 : ℤ) • φ P1 = (-11 : ℤ) • P1 ∧ (4 : ℤ) • φ P2 = (11 : ℤ) • P2) := by
  have htr : ∀ P : G, psi137 φ P + psi137d φ P = (22 : ℤ) • P := fun P => by
    unfold psi137 psi137d
    have htr_eq : (22 : ℤ) • P = (11 : ℤ) • P + (11 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi137d φ (psi137 φ P) = (137 : ℤ) • P := fun P => by
    unfold psi137d psi137
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (137 : ℤ) • P = (121 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi137 φ (psi137d φ P) = (137 : ℤ) • P := fun P => by
    unfold psi137 psi137d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (137 : ℤ) • P = (121 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi137 φ (psi137 φ P) - (22 : ℤ) • psi137 φ P + (137 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi137 φ P)
    rw [hnorm1 P] at h1
    calc psi137 φ (psi137 φ P) - (22 : ℤ) • psi137 φ P + (137 : ℤ) • P
        = (psi137 φ (psi137 φ P) + (137 : ℤ) • P) - (22 : ℤ) • psi137 φ P := by abel
      _ = (22 : ℤ) • psi137 φ P - (22 : ℤ) • psi137 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi137 φ P = 0 → (137 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi137d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi137d φ P = 0 → (137 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi137; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi137 φ P = 0 → psi137d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h137P : (137 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (22 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 81 * 22 - 13 * 137 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (81 * 22 - 13 * 137 : ℤ) • P := by rw [hbez]
      _ = (81 : ℤ) • ((22 : ℤ) • P) - (13 : ℤ) • ((137 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h137P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h137P
  set P1 := (81 : ℤ) • psi137d φ P
  set P2 := (81 : ℤ) • psi137 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (81 * 22 : ℤ) = 1 + 13 * 137 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h137P, zsmul_zero, add_zero]
  have hk1 : psi137 φ P1 = 0 := by
    dsimp only [P1]; unfold psi137
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (11 : ℤ) 81, mul_comm (4 : ℤ) 81,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (11 : ℤ) • psi137d φ P + (4 : ℤ) • φ (psi137d φ P) = psi137 φ (psi137d φ P) := rfl
    rw [this, hnorm2 P, h137P, zsmul_zero]
  have hk2 : psi137d φ P2 = 0 := by
    dsimp only [P2]; unfold psi137d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (11 : ℤ) 81, mul_comm (4 : ℤ) 81,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (11 : ℤ) • psi137 φ P - (4 : ℤ) • φ (psi137 φ P) = psi137d φ (psi137 φ P) := rfl
    rw [this, hnorm1 P, h137P, zsmul_zero]
  have ha1 : (4 : ℤ) • φ P1 = (-11 : ℤ) • P1 := by
    unfold psi137 at hk1
    calc (4 : ℤ) • φ P1 = ((11 : ℤ) • P1 + (4 : ℤ) • φ P1) - (11 : ℤ) • P1 := by abel
      _ = 0 - (11 : ℤ) • P1 := by rw [hk1]
      _ = (-11 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (4 : ℤ) • φ P2 = (11 : ℤ) • P2 := by
    unfold psi137d at hk2
    calc (4 : ℤ) • φ P2 = (11 : ℤ) • P2 - ((11 : ℤ) • P2 - (4 : ℤ) • φ P2) := by abel
      _ = (11 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (11 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B75E_2
