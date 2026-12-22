import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B95E_2

def psi373 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (18 : ℤ) • P + (7 : ℤ) • φ P

def psi373d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (18 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 373` (`373 = 18^2 + 7^2`, trace `36`, Bezout `114*36 - 11*373 = 1`)
    CM Endomorphism `[18 + 7i]`, Dual `[18 - 7i]`, Cayley-Hamilton & Canonical `E[373]` Splitting Theorem. -/
theorem j1728_split_prime_373_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi373 φ P + psi373d φ P = (36 : ℤ) • P) ∧
    (∀ P : G, psi373d φ (psi373 φ P) = (373 : ℤ) • P ∧ psi373 φ (psi373d φ P) = (373 : ℤ) • P) ∧
    (∀ P : G, psi373 φ (psi373 φ P) - (36 : ℤ) • psi373 φ P + (373 : ℤ) • P = 0) ∧
    (∀ P : G, psi373 φ P = 0 → (373 : ℤ) • P = 0) ∧
    (∀ P : G, psi373d φ P = 0 → (373 : ℤ) • P = 0) ∧
    (∀ P : G, psi373 φ P = 0 → psi373d φ P = 0 → P = 0) ∧
    (∀ P : G, (373 : ℤ) • P = 0 →
      let P1 := (114 : ℤ) • psi373d φ P
      let P2 := (114 : ℤ) • psi373 φ P
      P = P1 + P2 ∧ psi373 φ P1 = 0 ∧ psi373d φ P2 = 0 ∧
      (7 : ℤ) • φ P1 = (-18 : ℤ) • P1 ∧ (7 : ℤ) • φ P2 = (18 : ℤ) • P2) := by
  have htr : ∀ P : G, psi373 φ P + psi373d φ P = (36 : ℤ) • P := fun P => by
    unfold psi373 psi373d
    have htr_eq : (36 : ℤ) • P = (18 : ℤ) • P + (18 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi373d φ (psi373 φ P) = (373 : ℤ) • P := fun P => by
    unfold psi373d psi373
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (373 : ℤ) • P = (324 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi373 φ (psi373d φ P) = (373 : ℤ) • P := fun P => by
    unfold psi373 psi373d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (373 : ℤ) • P = (324 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi373 φ (psi373 φ P) - (36 : ℤ) • psi373 φ P + (373 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi373 φ P)
    rw [hnorm1 P] at h1
    calc psi373 φ (psi373 φ P) - (36 : ℤ) • psi373 φ P + (373 : ℤ) • P
        = (psi373 φ (psi373 φ P) + (373 : ℤ) • P) - (36 : ℤ) • psi373 φ P := by abel
      _ = (36 : ℤ) • psi373 φ P - (36 : ℤ) • psi373 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi373 φ P = 0 → (373 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi373d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi373d φ P = 0 → (373 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi373; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi373 φ P = 0 → psi373d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h373P : (373 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (36 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 114 * 36 - 11 * 373 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (114 * 36 - 11 * 373 : ℤ) • P := by congr 1
      _ = (114 : ℤ) • ((36 : ℤ) • P) - (11 : ℤ) • ((373 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h373P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h373P
  set P1 := (114 : ℤ) • psi373d φ P
  set P2 := (114 : ℤ) • psi373 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (114 * 36 : ℤ) = 1 + 11 * 373 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h373P, zsmul_zero, add_zero]
  have hk1 : psi373 φ P1 = 0 := by
    dsimp only [P1]; unfold psi373
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (18 : ℤ) 114, mul_comm (7 : ℤ) 114,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (18 : ℤ) • psi373d φ P + (7 : ℤ) • φ (psi373d φ P) = psi373 φ (psi373d φ P) := rfl
    rw [this, hnorm2 P, h373P, zsmul_zero]
  have hk2 : psi373d φ P2 = 0 := by
    dsimp only [P2]; unfold psi373d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (18 : ℤ) 114, mul_comm (7 : ℤ) 114,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (18 : ℤ) • psi373 φ P - (7 : ℤ) • φ (psi373 φ P) = psi373d φ (psi373 φ P) := rfl
    rw [this, hnorm1 P, h373P, zsmul_zero]
  have ha1 : (7 : ℤ) • φ P1 = (-18 : ℤ) • P1 := by
    unfold psi373 at hk1
    calc (7 : ℤ) • φ P1 = ((18 : ℤ) • P1 + (7 : ℤ) • φ P1) - (18 : ℤ) • P1 := by abel
      _ = 0 - (18 : ℤ) • P1 := by rw [hk1]
      _ = (-18 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (7 : ℤ) • φ P2 = (18 : ℤ) • P2 := by
    unfold psi373d at hk2
    calc (7 : ℤ) • φ P2 = (18 : ℤ) • P2 - ((18 : ℤ) • P2 - (7 : ℤ) • φ P2) := by abel
      _ = (18 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (18 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B95E_2
