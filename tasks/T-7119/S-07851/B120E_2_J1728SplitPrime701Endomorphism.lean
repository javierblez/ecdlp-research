import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B120E_2

def psi701 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P + (5 : ℤ) • φ P

def psi701d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 701` (`701 = 26^2 + 5^2`, trace `52`, Bezout `364*52 - 27*701 = 1`)
    CM Endomorphism `[26 + 5i]`, Dual `[26 - 5i]`, Cayley-Hamilton & Canonical `E[701]` Splitting Theorem. -/
theorem j1728_split_prime_701_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi701 φ P + psi701d φ P = (52 : ℤ) • P) ∧
    (∀ P : G, psi701d φ (psi701 φ P) = (701 : ℤ) • P ∧ psi701 φ (psi701d φ P) = (701 : ℤ) • P) ∧
    (∀ P : G, psi701 φ (psi701 φ P) - (52 : ℤ) • psi701 φ P + (701 : ℤ) • P = 0) ∧
    (∀ P : G, psi701 φ P = 0 → (701 : ℤ) • P = 0) ∧
    (∀ P : G, psi701d φ P = 0 → (701 : ℤ) • P = 0) ∧
    (∀ P : G, psi701 φ P = 0 → psi701d φ P = 0 → P = 0) ∧
    (∀ P : G, (701 : ℤ) • P = 0 →
      let P1 := (364 : ℤ) • psi701d φ P
      let P2 := (364 : ℤ) • psi701 φ P
      P = P1 + P2 ∧ psi701 φ P1 = 0 ∧ psi701d φ P2 = 0 ∧
      (5 : ℤ) • φ P1 = (-26 : ℤ) • P1 ∧ (5 : ℤ) • φ P2 = (26 : ℤ) • P2) := by
  have htr : ∀ P : G, psi701 φ P + psi701d φ P = (52 : ℤ) • P := fun P => by
    unfold psi701 psi701d
    have htr_eq : (52 : ℤ) • P = (26 : ℤ) • P + (26 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi701d φ (psi701 φ P) = (701 : ℤ) • P := fun P => by
    unfold psi701d psi701
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (701 : ℤ) • P = (676 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi701 φ (psi701d φ P) = (701 : ℤ) • P := fun P => by
    unfold psi701 psi701d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (701 : ℤ) • P = (676 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi701 φ (psi701 φ P) - (52 : ℤ) • psi701 φ P + (701 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi701 φ P)
    rw [hnorm1 P] at h1
    calc psi701 φ (psi701 φ P) - (52 : ℤ) • psi701 φ P + (701 : ℤ) • P
        = (psi701 φ (psi701 φ P) + (701 : ℤ) • P) - (52 : ℤ) • psi701 φ P := by abel
      _ = (52 : ℤ) • psi701 φ P - (52 : ℤ) • psi701 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi701 φ P = 0 → (701 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi701d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi701d φ P = 0 → (701 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi701; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi701 φ P = 0 → psi701d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h701P : (701 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (52 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 364 * 52 - 27 * 701 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (364 * 52 - 27 * 701 : ℤ) • P := by congr 1
      _ = (364 : ℤ) • ((52 : ℤ) • P) - (27 : ℤ) • ((701 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h701P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h701P
  set P1 := (364 : ℤ) • psi701d φ P
  set P2 := (364 : ℤ) • psi701 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (364 * 52 : ℤ) = 1 + 27 * 701 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h701P, zsmul_zero, add_zero]
  have hk1 : psi701 φ P1 = 0 := by
    dsimp only [P1]; unfold psi701
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 364, mul_comm (5 : ℤ) 364,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (26 : ℤ) • psi701d φ P + (5 : ℤ) • φ (psi701d φ P) = psi701 φ (psi701d φ P) := rfl
    rw [this, hnorm2 P, h701P, zsmul_zero]
  have hk2 : psi701d φ P2 = 0 := by
    dsimp only [P2]; unfold psi701d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 364, mul_comm (5 : ℤ) 364,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (26 : ℤ) • psi701 φ P - (5 : ℤ) • φ (psi701 φ P) = psi701d φ (psi701 φ P) := rfl
    rw [this, hnorm1 P, h701P, zsmul_zero]
  have ha1 : (5 : ℤ) • φ P1 = (-26 : ℤ) • P1 := by
    unfold psi701 at hk1
    calc (5 : ℤ) • φ P1 = ((26 : ℤ) • P1 + (5 : ℤ) • φ P1) - (26 : ℤ) • P1 := by abel
      _ = 0 - (26 : ℤ) • P1 := by rw [hk1]
      _ = (-26 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (5 : ℤ) • φ P2 = (26 : ℤ) • P2 := by
    unfold psi701d at hk2
    calc (5 : ℤ) • φ P2 = (26 : ℤ) • P2 - ((26 : ℤ) • P2 - (5 : ℤ) • φ P2) := by abel
      _ = (26 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (26 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B120E_2
