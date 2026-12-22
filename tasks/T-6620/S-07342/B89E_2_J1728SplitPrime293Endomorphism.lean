import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B89E_2

def psi293 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P + (2 : ℤ) • φ P

def psi293d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 293` (`293 = 17^2 + 2^2`, trace `34`, Bezout `181*34 - 21*293 = 1`)
    CM Endomorphism `[17 + 2i]`, Dual `[17 - 2i]`, Cayley-Hamilton & Canonical `E[293]` Splitting Theorem. -/
theorem j1728_split_prime_293_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi293 φ P + psi293d φ P = (34 : ℤ) • P) ∧
    (∀ P : G, psi293d φ (psi293 φ P) = (293 : ℤ) • P ∧ psi293 φ (psi293d φ P) = (293 : ℤ) • P) ∧
    (∀ P : G, psi293 φ (psi293 φ P) - (34 : ℤ) • psi293 φ P + (293 : ℤ) • P = 0) ∧
    (∀ P : G, psi293 φ P = 0 → (293 : ℤ) • P = 0) ∧
    (∀ P : G, psi293d φ P = 0 → (293 : ℤ) • P = 0) ∧
    (∀ P : G, psi293 φ P = 0 → psi293d φ P = 0 → P = 0) ∧
    (∀ P : G, (293 : ℤ) • P = 0 →
      let P1 := (181 : ℤ) • psi293d φ P
      let P2 := (181 : ℤ) • psi293 φ P
      P = P1 + P2 ∧ psi293 φ P1 = 0 ∧ psi293d φ P2 = 0 ∧
      (2 : ℤ) • φ P1 = (-17 : ℤ) • P1 ∧ (2 : ℤ) • φ P2 = (17 : ℤ) • P2) := by
  have htr : ∀ P : G, psi293 φ P + psi293d φ P = (34 : ℤ) • P := fun P => by
    unfold psi293 psi293d
    have htr_eq : (34 : ℤ) • P = (17 : ℤ) • P + (17 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi293d φ (psi293 φ P) = (293 : ℤ) • P := fun P => by
    unfold psi293d psi293
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (293 : ℤ) • P = (289 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi293 φ (psi293d φ P) = (293 : ℤ) • P := fun P => by
    unfold psi293 psi293d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (293 : ℤ) • P = (289 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi293 φ (psi293 φ P) - (34 : ℤ) • psi293 φ P + (293 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi293 φ P)
    rw [hnorm1 P] at h1
    calc psi293 φ (psi293 φ P) - (34 : ℤ) • psi293 φ P + (293 : ℤ) • P
        = (psi293 φ (psi293 φ P) + (293 : ℤ) • P) - (34 : ℤ) • psi293 φ P := by abel
      _ = (34 : ℤ) • psi293 φ P - (34 : ℤ) • psi293 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi293 φ P = 0 → (293 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi293d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi293d φ P = 0 → (293 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi293; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi293 φ P = 0 → psi293d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h293P : (293 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (34 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 181 * 34 - 21 * 293 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (181 * 34 - 21 * 293 : ℤ) • P := by congr 1
      _ = (181 : ℤ) • ((34 : ℤ) • P) - (21 : ℤ) • ((293 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h293P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h293P
  set P1 := (181 : ℤ) • psi293d φ P
  set P2 := (181 : ℤ) • psi293 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (181 * 34 : ℤ) = 1 + 21 * 293 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h293P, zsmul_zero, add_zero]
  have hk1 : psi293 φ P1 = 0 := by
    dsimp only [P1]; unfold psi293
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (17 : ℤ) 181, mul_comm (2 : ℤ) 181,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (17 : ℤ) • psi293d φ P + (2 : ℤ) • φ (psi293d φ P) = psi293 φ (psi293d φ P) := rfl
    rw [this, hnorm2 P, h293P, zsmul_zero]
  have hk2 : psi293d φ P2 = 0 := by
    dsimp only [P2]; unfold psi293d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (17 : ℤ) 181, mul_comm (2 : ℤ) 181,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (17 : ℤ) • psi293 φ P - (2 : ℤ) • φ (psi293 φ P) = psi293d φ (psi293 φ P) := rfl
    rw [this, hnorm1 P, h293P, zsmul_zero]
  have ha1 : (2 : ℤ) • φ P1 = (-17 : ℤ) • P1 := by
    unfold psi293 at hk1
    calc (2 : ℤ) • φ P1 = ((17 : ℤ) • P1 + (2 : ℤ) • φ P1) - (17 : ℤ) • P1 := by abel
      _ = 0 - (17 : ℤ) • P1 := by rw [hk1]
      _ = (-17 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (2 : ℤ) • φ P2 = (17 : ℤ) • P2 := by
    unfold psi293d at hk2
    calc (2 : ℤ) • φ P2 = (17 : ℤ) • P2 - ((17 : ℤ) • P2 - (2 : ℤ) • φ P2) := by abel
      _ = (17 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (17 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B89E_2
