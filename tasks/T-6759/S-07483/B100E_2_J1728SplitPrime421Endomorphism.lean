import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B100E_2

def psi421 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P + (14 : ℤ) • φ P

def psi421d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P - (14 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 421` (`421 = 15^2 + 14^2`, trace `30`, Bezout `407*30 - 29*421 = 1`)
    CM Endomorphism `[15 + 14i]`, Dual `[15 - 14i]`, Cayley-Hamilton & Canonical `E[421]` Splitting Theorem. -/
theorem j1728_split_prime_421_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi421 φ P + psi421d φ P = (30 : ℤ) • P) ∧
    (∀ P : G, psi421d φ (psi421 φ P) = (421 : ℤ) • P ∧ psi421 φ (psi421d φ P) = (421 : ℤ) • P) ∧
    (∀ P : G, psi421 φ (psi421 φ P) - (30 : ℤ) • psi421 φ P + (421 : ℤ) • P = 0) ∧
    (∀ P : G, psi421 φ P = 0 → (421 : ℤ) • P = 0) ∧
    (∀ P : G, psi421d φ P = 0 → (421 : ℤ) • P = 0) ∧
    (∀ P : G, psi421 φ P = 0 → psi421d φ P = 0 → P = 0) ∧
    (∀ P : G, (421 : ℤ) • P = 0 →
      let P1 := (407 : ℤ) • psi421d φ P
      let P2 := (407 : ℤ) • psi421 φ P
      P = P1 + P2 ∧ psi421 φ P1 = 0 ∧ psi421d φ P2 = 0 ∧
      (14 : ℤ) • φ P1 = (-15 : ℤ) • P1 ∧ (14 : ℤ) • φ P2 = (15 : ℤ) • P2) := by
  have htr : ∀ P : G, psi421 φ P + psi421d φ P = (30 : ℤ) • P := fun P => by
    unfold psi421 psi421d
    have htr_eq : (30 : ℤ) • P = (15 : ℤ) • P + (15 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi421d φ (psi421 φ P) = (421 : ℤ) • P := fun P => by
    unfold psi421d psi421
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (421 : ℤ) • P = (225 : ℤ) • P + (196 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi421 φ (psi421d φ P) = (421 : ℤ) • P := fun P => by
    unfold psi421 psi421d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (421 : ℤ) • P = (225 : ℤ) • P + (196 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi421 φ (psi421 φ P) - (30 : ℤ) • psi421 φ P + (421 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi421 φ P)
    rw [hnorm1 P] at h1
    calc psi421 φ (psi421 φ P) - (30 : ℤ) • psi421 φ P + (421 : ℤ) • P
        = (psi421 φ (psi421 φ P) + (421 : ℤ) • P) - (30 : ℤ) • psi421 φ P := by abel
      _ = (30 : ℤ) • psi421 φ P - (30 : ℤ) • psi421 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi421 φ P = 0 → (421 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi421d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi421d φ P = 0 → (421 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi421; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi421 φ P = 0 → psi421d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h421P : (421 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (30 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 407 * 30 - 29 * 421 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (407 * 30 - 29 * 421 : ℤ) • P := by congr 1
      _ = (407 : ℤ) • ((30 : ℤ) • P) - (29 : ℤ) • ((421 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h421P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h421P
  set P1 := (407 : ℤ) • psi421d φ P
  set P2 := (407 : ℤ) • psi421 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (407 * 30 : ℤ) = 1 + 29 * 421 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h421P, zsmul_zero, add_zero]
  have hk1 : psi421 φ P1 = 0 := by
    dsimp only [P1]; unfold psi421
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 407, mul_comm (14 : ℤ) 407,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (15 : ℤ) • psi421d φ P + (14 : ℤ) • φ (psi421d φ P) = psi421 φ (psi421d φ P) := rfl
    rw [this, hnorm2 P, h421P, zsmul_zero]
  have hk2 : psi421d φ P2 = 0 := by
    dsimp only [P2]; unfold psi421d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 407, mul_comm (14 : ℤ) 407,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (15 : ℤ) • psi421 φ P - (14 : ℤ) • φ (psi421 φ P) = psi421d φ (psi421 φ P) := rfl
    rw [this, hnorm1 P, h421P, zsmul_zero]
  have ha1 : (14 : ℤ) • φ P1 = (-15 : ℤ) • P1 := by
    unfold psi421 at hk1
    calc (14 : ℤ) • φ P1 = ((15 : ℤ) • P1 + (14 : ℤ) • φ P1) - (15 : ℤ) • P1 := by abel
      _ = 0 - (15 : ℤ) • P1 := by rw [hk1]
      _ = (-15 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (14 : ℤ) • φ P2 = (15 : ℤ) • P2 := by
    unfold psi421d at hk2
    calc (14 : ℤ) • φ P2 = (15 : ℤ) • P2 - ((15 : ℤ) • P2 - (14 : ℤ) • φ P2) := by abel
      _ = (15 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (15 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B100E_2
