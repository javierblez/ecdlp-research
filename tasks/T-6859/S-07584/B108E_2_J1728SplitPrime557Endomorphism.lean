import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B108E_2

def psi557 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (14 : ℤ) • φ P

def psi557d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P - (14 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 557` (`557 = 19^2 + 14^2`, trace `38`, Bezout `44*38 - 3*557 = 1`)
    CM Endomorphism `[19 + 14i]`, Dual `[19 - 14i]`, Cayley-Hamilton & Canonical `E[557]` Splitting Theorem. -/
theorem j1728_split_prime_557_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi557 φ P + psi557d φ P = (38 : ℤ) • P) ∧
    (∀ P : G, psi557d φ (psi557 φ P) = (557 : ℤ) • P ∧ psi557 φ (psi557d φ P) = (557 : ℤ) • P) ∧
    (∀ P : G, psi557 φ (psi557 φ P) - (38 : ℤ) • psi557 φ P + (557 : ℤ) • P = 0) ∧
    (∀ P : G, psi557 φ P = 0 → (557 : ℤ) • P = 0) ∧
    (∀ P : G, psi557d φ P = 0 → (557 : ℤ) • P = 0) ∧
    (∀ P : G, psi557 φ P = 0 → psi557d φ P = 0 → P = 0) ∧
    (∀ P : G, (557 : ℤ) • P = 0 →
      let P1 := (44 : ℤ) • psi557d φ P
      let P2 := (44 : ℤ) • psi557 φ P
      P = P1 + P2 ∧ psi557 φ P1 = 0 ∧ psi557d φ P2 = 0 ∧
      (14 : ℤ) • φ P1 = (-19 : ℤ) • P1 ∧ (14 : ℤ) • φ P2 = (19 : ℤ) • P2) := by
  have htr : ∀ P : G, psi557 φ P + psi557d φ P = (38 : ℤ) • P := fun P => by
    unfold psi557 psi557d
    have htr_eq : (38 : ℤ) • P = (19 : ℤ) • P + (19 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi557d φ (psi557 φ P) = (557 : ℤ) • P := fun P => by
    unfold psi557d psi557
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (557 : ℤ) • P = (361 : ℤ) • P + (196 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi557 φ (psi557d φ P) = (557 : ℤ) • P := fun P => by
    unfold psi557 psi557d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (557 : ℤ) • P = (361 : ℤ) • P + (196 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi557 φ (psi557 φ P) - (38 : ℤ) • psi557 φ P + (557 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi557 φ P)
    rw [hnorm1 P] at h1
    calc psi557 φ (psi557 φ P) - (38 : ℤ) • psi557 φ P + (557 : ℤ) • P
        = (psi557 φ (psi557 φ P) + (557 : ℤ) • P) - (38 : ℤ) • psi557 φ P := by abel
      _ = (38 : ℤ) • psi557 φ P - (38 : ℤ) • psi557 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi557 φ P = 0 → (557 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi557d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi557d φ P = 0 → (557 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi557; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi557 φ P = 0 → psi557d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h557P : (557 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (38 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 44 * 38 - 3 * 557 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (44 * 38 - 3 * 557 : ℤ) • P := by congr 1
      _ = (44 : ℤ) • ((38 : ℤ) • P) - (3 : ℤ) • ((557 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h557P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h557P
  set P1 := (44 : ℤ) • psi557d φ P
  set P2 := (44 : ℤ) • psi557 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (44 * 38 : ℤ) = 1 + 3 * 557 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h557P, zsmul_zero, add_zero]
  have hk1 : psi557 φ P1 = 0 := by
    dsimp only [P1]; unfold psi557
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 44, mul_comm (14 : ℤ) 44,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (19 : ℤ) • psi557d φ P + (14 : ℤ) • φ (psi557d φ P) = psi557 φ (psi557d φ P) := rfl
    rw [this, hnorm2 P, h557P, zsmul_zero]
  have hk2 : psi557d φ P2 = 0 := by
    dsimp only [P2]; unfold psi557d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 44, mul_comm (14 : ℤ) 44,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (19 : ℤ) • psi557 φ P - (14 : ℤ) • φ (psi557 φ P) = psi557d φ (psi557 φ P) := rfl
    rw [this, hnorm1 P, h557P, zsmul_zero]
  have ha1 : (14 : ℤ) • φ P1 = (-19 : ℤ) • P1 := by
    unfold psi557 at hk1
    calc (14 : ℤ) • φ P1 = ((19 : ℤ) • P1 + (14 : ℤ) • φ P1) - (19 : ℤ) • P1 := by abel
      _ = 0 - (19 : ℤ) • P1 := by rw [hk1]
      _ = (-19 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (14 : ℤ) • φ P2 = (19 : ℤ) • P2 := by
    unfold psi557d at hk2
    calc (14 : ℤ) • φ P2 = (19 : ℤ) • P2 - ((19 : ℤ) • P2 - (14 : ℤ) • φ P2) := by abel
      _ = (19 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (19 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B108E_2
