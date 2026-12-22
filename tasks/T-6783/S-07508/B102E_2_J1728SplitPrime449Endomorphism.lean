import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B102E_2

def psi449 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P + (7 : ℤ) • φ P

def psi449d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 449` (`449 = 20^2 + 7^2`, trace `40`, Bezout `348*40 - 31*449 = 1`)
    CM Endomorphism `[20 + 7i]`, Dual `[20 - 7i]`, Cayley-Hamilton & Canonical `E[449]` Splitting Theorem. -/
theorem j1728_split_prime_449_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi449 φ P + psi449d φ P = (40 : ℤ) • P) ∧
    (∀ P : G, psi449d φ (psi449 φ P) = (449 : ℤ) • P ∧ psi449 φ (psi449d φ P) = (449 : ℤ) • P) ∧
    (∀ P : G, psi449 φ (psi449 φ P) - (40 : ℤ) • psi449 φ P + (449 : ℤ) • P = 0) ∧
    (∀ P : G, psi449 φ P = 0 → (449 : ℤ) • P = 0) ∧
    (∀ P : G, psi449d φ P = 0 → (449 : ℤ) • P = 0) ∧
    (∀ P : G, psi449 φ P = 0 → psi449d φ P = 0 → P = 0) ∧
    (∀ P : G, (449 : ℤ) • P = 0 →
      let P1 := (348 : ℤ) • psi449d φ P
      let P2 := (348 : ℤ) • psi449 φ P
      P = P1 + P2 ∧ psi449 φ P1 = 0 ∧ psi449d φ P2 = 0 ∧
      (7 : ℤ) • φ P1 = (-20 : ℤ) • P1 ∧ (7 : ℤ) • φ P2 = (20 : ℤ) • P2) := by
  have htr : ∀ P : G, psi449 φ P + psi449d φ P = (40 : ℤ) • P := fun P => by
    unfold psi449 psi449d
    have htr_eq : (40 : ℤ) • P = (20 : ℤ) • P + (20 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi449d φ (psi449 φ P) = (449 : ℤ) • P := fun P => by
    unfold psi449d psi449
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (449 : ℤ) • P = (400 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi449 φ (psi449d φ P) = (449 : ℤ) • P := fun P => by
    unfold psi449 psi449d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (449 : ℤ) • P = (400 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi449 φ (psi449 φ P) - (40 : ℤ) • psi449 φ P + (449 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi449 φ P)
    rw [hnorm1 P] at h1
    calc psi449 φ (psi449 φ P) - (40 : ℤ) • psi449 φ P + (449 : ℤ) • P
        = (psi449 φ (psi449 φ P) + (449 : ℤ) • P) - (40 : ℤ) • psi449 φ P := by abel
      _ = (40 : ℤ) • psi449 φ P - (40 : ℤ) • psi449 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi449 φ P = 0 → (449 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi449d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi449d φ P = 0 → (449 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi449; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi449 φ P = 0 → psi449d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h449P : (449 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (40 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 348 * 40 - 31 * 449 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (348 * 40 - 31 * 449 : ℤ) • P := by congr 1
      _ = (348 : ℤ) • ((40 : ℤ) • P) - (31 : ℤ) • ((449 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h449P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h449P
  set P1 := (348 : ℤ) • psi449d φ P
  set P2 := (348 : ℤ) • psi449 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (348 * 40 : ℤ) = 1 + 31 * 449 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h449P, zsmul_zero, add_zero]
  have hk1 : psi449 φ P1 = 0 := by
    dsimp only [P1]; unfold psi449
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 348, mul_comm (7 : ℤ) 348,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (20 : ℤ) • psi449d φ P + (7 : ℤ) • φ (psi449d φ P) = psi449 φ (psi449d φ P) := rfl
    rw [this, hnorm2 P, h449P, zsmul_zero]
  have hk2 : psi449d φ P2 = 0 := by
    dsimp only [P2]; unfold psi449d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 348, mul_comm (7 : ℤ) 348,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (20 : ℤ) • psi449 φ P - (7 : ℤ) • φ (psi449 φ P) = psi449d φ (psi449 φ P) := rfl
    rw [this, hnorm1 P, h449P, zsmul_zero]
  have ha1 : (7 : ℤ) • φ P1 = (-20 : ℤ) • P1 := by
    unfold psi449 at hk1
    calc (7 : ℤ) • φ P1 = ((20 : ℤ) • P1 + (7 : ℤ) • φ P1) - (20 : ℤ) • P1 := by abel
      _ = 0 - (20 : ℤ) • P1 := by rw [hk1]
      _ = (-20 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (7 : ℤ) • φ P2 = (20 : ℤ) • P2 := by
    unfold psi449d at hk2
    calc (7 : ℤ) • φ P2 = (20 : ℤ) • P2 - ((20 : ℤ) • P2 - (7 : ℤ) • φ P2) := by abel
      _ = (20 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (20 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B102E_2
