import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B94E_2

def psi353 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P + (8 : ℤ) • φ P

def psi353d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P - (8 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 353` (`353 = 17^2 + 8^2`, trace `34`, Bezout `135*34 - 13*353 = 1`)
    CM Endomorphism `[17 + 8i]`, Dual `[17 - 8i]`, Cayley-Hamilton & Canonical `E[353]` Splitting Theorem. -/
theorem j1728_split_prime_353_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi353 φ P + psi353d φ P = (34 : ℤ) • P) ∧
    (∀ P : G, psi353d φ (psi353 φ P) = (353 : ℤ) • P ∧ psi353 φ (psi353d φ P) = (353 : ℤ) • P) ∧
    (∀ P : G, psi353 φ (psi353 φ P) - (34 : ℤ) • psi353 φ P + (353 : ℤ) • P = 0) ∧
    (∀ P : G, psi353 φ P = 0 → (353 : ℤ) • P = 0) ∧
    (∀ P : G, psi353d φ P = 0 → (353 : ℤ) • P = 0) ∧
    (∀ P : G, psi353 φ P = 0 → psi353d φ P = 0 → P = 0) ∧
    (∀ P : G, (353 : ℤ) • P = 0 →
      let P1 := (135 : ℤ) • psi353d φ P
      let P2 := (135 : ℤ) • psi353 φ P
      P = P1 + P2 ∧ psi353 φ P1 = 0 ∧ psi353d φ P2 = 0 ∧
      (8 : ℤ) • φ P1 = (-17 : ℤ) • P1 ∧ (8 : ℤ) • φ P2 = (17 : ℤ) • P2) := by
  have htr : ∀ P : G, psi353 φ P + psi353d φ P = (34 : ℤ) • P := fun P => by
    unfold psi353 psi353d
    have htr_eq : (34 : ℤ) • P = (17 : ℤ) • P + (17 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi353d φ (psi353 φ P) = (353 : ℤ) • P := fun P => by
    unfold psi353d psi353
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (353 : ℤ) • P = (289 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi353 φ (psi353d φ P) = (353 : ℤ) • P := fun P => by
    unfold psi353 psi353d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (353 : ℤ) • P = (289 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi353 φ (psi353 φ P) - (34 : ℤ) • psi353 φ P + (353 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi353 φ P)
    rw [hnorm1 P] at h1
    calc psi353 φ (psi353 φ P) - (34 : ℤ) • psi353 φ P + (353 : ℤ) • P
        = (psi353 φ (psi353 φ P) + (353 : ℤ) • P) - (34 : ℤ) • psi353 φ P := by abel
      _ = (34 : ℤ) • psi353 φ P - (34 : ℤ) • psi353 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi353 φ P = 0 → (353 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi353d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi353d φ P = 0 → (353 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi353; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi353 φ P = 0 → psi353d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h353P : (353 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (34 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 135 * 34 - 13 * 353 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (135 * 34 - 13 * 353 : ℤ) • P := by congr 1
      _ = (135 : ℤ) • ((34 : ℤ) • P) - (13 : ℤ) • ((353 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h353P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h353P
  set P1 := (135 : ℤ) • psi353d φ P
  set P2 := (135 : ℤ) • psi353 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (135 * 34 : ℤ) = 1 + 13 * 353 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h353P, zsmul_zero, add_zero]
  have hk1 : psi353 φ P1 = 0 := by
    dsimp only [P1]; unfold psi353
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (17 : ℤ) 135, mul_comm (8 : ℤ) 135,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (17 : ℤ) • psi353d φ P + (8 : ℤ) • φ (psi353d φ P) = psi353 φ (psi353d φ P) := rfl
    rw [this, hnorm2 P, h353P, zsmul_zero]
  have hk2 : psi353d φ P2 = 0 := by
    dsimp only [P2]; unfold psi353d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (17 : ℤ) 135, mul_comm (8 : ℤ) 135,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (17 : ℤ) • psi353 φ P - (8 : ℤ) • φ (psi353 φ P) = psi353d φ (psi353 φ P) := rfl
    rw [this, hnorm1 P, h353P, zsmul_zero]
  have ha1 : (8 : ℤ) • φ P1 = (-17 : ℤ) • P1 := by
    unfold psi353 at hk1
    calc (8 : ℤ) • φ P1 = ((17 : ℤ) • P1 + (8 : ℤ) • φ P1) - (17 : ℤ) • P1 := by abel
      _ = 0 - (17 : ℤ) • P1 := by rw [hk1]
      _ = (-17 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (8 : ℤ) • φ P2 = (17 : ℤ) • P2 := by
    unfold psi353d at hk2
    calc (8 : ℤ) • φ P2 = (17 : ℤ) • P2 - ((17 : ℤ) • P2 - (8 : ℤ) • φ P2) := by abel
      _ = (17 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (17 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B94E_2
