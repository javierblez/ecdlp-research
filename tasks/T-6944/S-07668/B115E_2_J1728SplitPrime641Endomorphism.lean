import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B115E_2

def psi641 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (25 : ℤ) • P + (4 : ℤ) • φ P

def psi641d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (25 : ℤ) • P - (4 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 641` (`641 = 25^2 + 4^2`, trace `50`, Bezout `500*50 - 39*641 = 1`)
    CM Endomorphism `[25 + 4i]`, Dual `[25 - 4i]`, Cayley-Hamilton & Canonical `E[641]` Splitting Theorem. -/
theorem j1728_split_prime_641_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi641 φ P + psi641d φ P = (50 : ℤ) • P) ∧
    (∀ P : G, psi641d φ (psi641 φ P) = (641 : ℤ) • P ∧ psi641 φ (psi641d φ P) = (641 : ℤ) • P) ∧
    (∀ P : G, psi641 φ (psi641 φ P) - (50 : ℤ) • psi641 φ P + (641 : ℤ) • P = 0) ∧
    (∀ P : G, psi641 φ P = 0 → (641 : ℤ) • P = 0) ∧
    (∀ P : G, psi641d φ P = 0 → (641 : ℤ) • P = 0) ∧
    (∀ P : G, psi641 φ P = 0 → psi641d φ P = 0 → P = 0) ∧
    (∀ P : G, (641 : ℤ) • P = 0 →
      let P1 := (500 : ℤ) • psi641d φ P
      let P2 := (500 : ℤ) • psi641 φ P
      P = P1 + P2 ∧ psi641 φ P1 = 0 ∧ psi641d φ P2 = 0 ∧
      (4 : ℤ) • φ P1 = (-25 : ℤ) • P1 ∧ (4 : ℤ) • φ P2 = (25 : ℤ) • P2) := by
  have htr : ∀ P : G, psi641 φ P + psi641d φ P = (50 : ℤ) • P := fun P => by
    unfold psi641 psi641d
    have htr_eq : (50 : ℤ) • P = (25 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi641d φ (psi641 φ P) = (641 : ℤ) • P := fun P => by
    unfold psi641d psi641
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (641 : ℤ) • P = (625 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi641 φ (psi641d φ P) = (641 : ℤ) • P := fun P => by
    unfold psi641 psi641d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (641 : ℤ) • P = (625 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi641 φ (psi641 φ P) - (50 : ℤ) • psi641 φ P + (641 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi641 φ P)
    rw [hnorm1 P] at h1
    calc psi641 φ (psi641 φ P) - (50 : ℤ) • psi641 φ P + (641 : ℤ) • P
        = (psi641 φ (psi641 φ P) + (641 : ℤ) • P) - (50 : ℤ) • psi641 φ P := by abel
      _ = (50 : ℤ) • psi641 φ P - (50 : ℤ) • psi641 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi641 φ P = 0 → (641 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi641d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi641d φ P = 0 → (641 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi641; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi641 φ P = 0 → psi641d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h641P : (641 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (50 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 500 * 50 - 39 * 641 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (500 * 50 - 39 * 641 : ℤ) • P := by congr 1
      _ = (500 : ℤ) • ((50 : ℤ) • P) - (39 : ℤ) • ((641 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h641P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h641P
  set P1 := (500 : ℤ) • psi641d φ P
  set P2 := (500 : ℤ) • psi641 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (500 * 50 : ℤ) = 1 + 39 * 641 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h641P, zsmul_zero, add_zero]
  have hk1 : psi641 φ P1 = 0 := by
    dsimp only [P1]; unfold psi641
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (25 : ℤ) 500, mul_comm (4 : ℤ) 500,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (25 : ℤ) • psi641d φ P + (4 : ℤ) • φ (psi641d φ P) = psi641 φ (psi641d φ P) := rfl
    rw [this, hnorm2 P, h641P, zsmul_zero]
  have hk2 : psi641d φ P2 = 0 := by
    dsimp only [P2]; unfold psi641d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (25 : ℤ) 500, mul_comm (4 : ℤ) 500,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (25 : ℤ) • psi641 φ P - (4 : ℤ) • φ (psi641 φ P) = psi641d φ (psi641 φ P) := rfl
    rw [this, hnorm1 P, h641P, zsmul_zero]
  have ha1 : (4 : ℤ) • φ P1 = (-25 : ℤ) • P1 := by
    unfold psi641 at hk1
    calc (4 : ℤ) • φ P1 = ((25 : ℤ) • P1 + (4 : ℤ) • φ P1) - (25 : ℤ) • P1 := by abel
      _ = 0 - (25 : ℤ) • P1 := by rw [hk1]
      _ = (-25 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (4 : ℤ) • φ P2 = (25 : ℤ) • P2 := by
    unfold psi641d at hk2
    calc (4 : ℤ) • φ P2 = (25 : ℤ) • P2 - ((25 : ℤ) • P2 - (4 : ℤ) • φ P2) := by abel
      _ = (25 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (25 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B115E_2
