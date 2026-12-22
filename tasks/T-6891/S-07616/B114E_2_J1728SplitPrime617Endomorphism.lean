import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B114E_2

def psi617 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (16 : ℤ) • φ P

def psi617d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P - (16 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 617` (`617 = 19^2 + 16^2`, trace `38`, Bezout `341*38 - 21*617 = 1`)
    CM Endomorphism `[19 + 16i]`, Dual `[19 - 16i]`, Cayley-Hamilton & Canonical `E[617]` Splitting Theorem. -/
theorem j1728_split_prime_617_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi617 φ P + psi617d φ P = (38 : ℤ) • P) ∧
    (∀ P : G, psi617d φ (psi617 φ P) = (617 : ℤ) • P ∧ psi617 φ (psi617d φ P) = (617 : ℤ) • P) ∧
    (∀ P : G, psi617 φ (psi617 φ P) - (38 : ℤ) • psi617 φ P + (617 : ℤ) • P = 0) ∧
    (∀ P : G, psi617 φ P = 0 → (617 : ℤ) • P = 0) ∧
    (∀ P : G, psi617d φ P = 0 → (617 : ℤ) • P = 0) ∧
    (∀ P : G, psi617 φ P = 0 → psi617d φ P = 0 → P = 0) ∧
    (∀ P : G, (617 : ℤ) • P = 0 →
      let P1 := (341 : ℤ) • psi617d φ P
      let P2 := (341 : ℤ) • psi617 φ P
      P = P1 + P2 ∧ psi617 φ P1 = 0 ∧ psi617d φ P2 = 0 ∧
      (16 : ℤ) • φ P1 = (-19 : ℤ) • P1 ∧ (16 : ℤ) • φ P2 = (19 : ℤ) • P2) := by
  have htr : ∀ P : G, psi617 φ P + psi617d φ P = (38 : ℤ) • P := fun P => by
    unfold psi617 psi617d
    have htr_eq : (38 : ℤ) • P = (19 : ℤ) • P + (19 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi617d φ (psi617 φ P) = (617 : ℤ) • P := fun P => by
    unfold psi617d psi617
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (617 : ℤ) • P = (361 : ℤ) • P + (256 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi617 φ (psi617d φ P) = (617 : ℤ) • P := fun P => by
    unfold psi617 psi617d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (617 : ℤ) • P = (361 : ℤ) • P + (256 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi617 φ (psi617 φ P) - (38 : ℤ) • psi617 φ P + (617 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi617 φ P)
    rw [hnorm1 P] at h1
    calc psi617 φ (psi617 φ P) - (38 : ℤ) • psi617 φ P + (617 : ℤ) • P
        = (psi617 φ (psi617 φ P) + (617 : ℤ) • P) - (38 : ℤ) • psi617 φ P := by abel
      _ = (38 : ℤ) • psi617 φ P - (38 : ℤ) • psi617 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi617 φ P = 0 → (617 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi617d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi617d φ P = 0 → (617 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi617; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi617 φ P = 0 → psi617d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h617P : (617 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (38 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 341 * 38 - 21 * 617 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (341 * 38 - 21 * 617 : ℤ) • P := by congr 1
      _ = (341 : ℤ) • ((38 : ℤ) • P) - (21 : ℤ) • ((617 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h617P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h617P
  set P1 := (341 : ℤ) • psi617d φ P
  set P2 := (341 : ℤ) • psi617 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (341 * 38 : ℤ) = 1 + 21 * 617 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h617P, zsmul_zero, add_zero]
  have hk1 : psi617 φ P1 = 0 := by
    dsimp only [P1]; unfold psi617
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 341, mul_comm (16 : ℤ) 341,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (19 : ℤ) • psi617d φ P + (16 : ℤ) • φ (psi617d φ P) = psi617 φ (psi617d φ P) := rfl
    rw [this, hnorm2 P, h617P, zsmul_zero]
  have hk2 : psi617d φ P2 = 0 := by
    dsimp only [P2]; unfold psi617d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 341, mul_comm (16 : ℤ) 341,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (19 : ℤ) • psi617 φ P - (16 : ℤ) • φ (psi617 φ P) = psi617d φ (psi617 φ P) := rfl
    rw [this, hnorm1 P, h617P, zsmul_zero]
  have ha1 : (16 : ℤ) • φ P1 = (-19 : ℤ) • P1 := by
    unfold psi617 at hk1
    calc (16 : ℤ) • φ P1 = ((19 : ℤ) • P1 + (16 : ℤ) • φ P1) - (19 : ℤ) • P1 := by abel
      _ = 0 - (19 : ℤ) • P1 := by rw [hk1]
      _ = (-19 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (16 : ℤ) • φ P2 = (19 : ℤ) • P2 := by
    unfold psi617d at hk2
    calc (16 : ℤ) • φ P2 = (19 : ℤ) • P2 - ((19 : ℤ) • P2 - (16 : ℤ) • φ P2) := by abel
      _ = (19 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (19 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B114E_2
