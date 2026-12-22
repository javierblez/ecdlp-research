import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B91E_2

def psi317 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P + (11 : ℤ) • φ P

def psi317d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P - (11 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 317` (`317 = 14^2 + 11^2`, trace `28`, Bezout `34*28 - 3*317 = 1`)
    CM Endomorphism `[14 + 11i]`, Dual `[14 - 11i]`, Cayley-Hamilton & Canonical `E[317]` Splitting Theorem. -/
theorem j1728_split_prime_317_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi317 φ P + psi317d φ P = (28 : ℤ) • P) ∧
    (∀ P : G, psi317d φ (psi317 φ P) = (317 : ℤ) • P ∧ psi317 φ (psi317d φ P) = (317 : ℤ) • P) ∧
    (∀ P : G, psi317 φ (psi317 φ P) - (28 : ℤ) • psi317 φ P + (317 : ℤ) • P = 0) ∧
    (∀ P : G, psi317 φ P = 0 → (317 : ℤ) • P = 0) ∧
    (∀ P : G, psi317d φ P = 0 → (317 : ℤ) • P = 0) ∧
    (∀ P : G, psi317 φ P = 0 → psi317d φ P = 0 → P = 0) ∧
    (∀ P : G, (317 : ℤ) • P = 0 →
      let P1 := (34 : ℤ) • psi317d φ P
      let P2 := (34 : ℤ) • psi317 φ P
      P = P1 + P2 ∧ psi317 φ P1 = 0 ∧ psi317d φ P2 = 0 ∧
      (11 : ℤ) • φ P1 = (-14 : ℤ) • P1 ∧ (11 : ℤ) • φ P2 = (14 : ℤ) • P2) := by
  have htr : ∀ P : G, psi317 φ P + psi317d φ P = (28 : ℤ) • P := fun P => by
    unfold psi317 psi317d
    have htr_eq : (28 : ℤ) • P = (14 : ℤ) • P + (14 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi317d φ (psi317 φ P) = (317 : ℤ) • P := fun P => by
    unfold psi317d psi317
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (317 : ℤ) • P = (196 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi317 φ (psi317d φ P) = (317 : ℤ) • P := fun P => by
    unfold psi317 psi317d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (317 : ℤ) • P = (196 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi317 φ (psi317 φ P) - (28 : ℤ) • psi317 φ P + (317 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi317 φ P)
    rw [hnorm1 P] at h1
    calc psi317 φ (psi317 φ P) - (28 : ℤ) • psi317 φ P + (317 : ℤ) • P
        = (psi317 φ (psi317 φ P) + (317 : ℤ) • P) - (28 : ℤ) • psi317 φ P := by abel
      _ = (28 : ℤ) • psi317 φ P - (28 : ℤ) • psi317 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi317 φ P = 0 → (317 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi317d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi317d φ P = 0 → (317 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi317; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi317 φ P = 0 → psi317d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h317P : (317 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (28 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 34 * 28 - 3 * 317 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (34 * 28 - 3 * 317 : ℤ) • P := by congr 1
      _ = (34 : ℤ) • ((28 : ℤ) • P) - (3 : ℤ) • ((317 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h317P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h317P
  set P1 := (34 : ℤ) • psi317d φ P
  set P2 := (34 : ℤ) • psi317 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (34 * 28 : ℤ) = 1 + 3 * 317 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h317P, zsmul_zero, add_zero]
  have hk1 : psi317 φ P1 = 0 := by
    dsimp only [P1]; unfold psi317
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (14 : ℤ) 34, mul_comm (11 : ℤ) 34,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (14 : ℤ) • psi317d φ P + (11 : ℤ) • φ (psi317d φ P) = psi317 φ (psi317d φ P) := rfl
    rw [this, hnorm2 P, h317P, zsmul_zero]
  have hk2 : psi317d φ P2 = 0 := by
    dsimp only [P2]; unfold psi317d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (14 : ℤ) 34, mul_comm (11 : ℤ) 34,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (14 : ℤ) • psi317 φ P - (11 : ℤ) • φ (psi317 φ P) = psi317d φ (psi317 φ P) := rfl
    rw [this, hnorm1 P, h317P, zsmul_zero]
  have ha1 : (11 : ℤ) • φ P1 = (-14 : ℤ) • P1 := by
    unfold psi317 at hk1
    calc (11 : ℤ) • φ P1 = ((14 : ℤ) • P1 + (11 : ℤ) • φ P1) - (14 : ℤ) • P1 := by abel
      _ = 0 - (14 : ℤ) • P1 := by rw [hk1]
      _ = (-14 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (11 : ℤ) • φ P2 = (14 : ℤ) • P2 := by
    unfold psi317d at hk2
    calc (11 : ℤ) • φ P2 = (14 : ℤ) • P2 - ((14 : ℤ) • P2 - (11 : ℤ) • φ P2) := by abel
      _ = (14 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (14 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B91E_2
