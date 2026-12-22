import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B84E_2

def psi241 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P + (4 : ℤ) • φ P

def psi241d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P - (4 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 241` (`241 = 15^2 + 4^2`, trace `30`, Bezout `233*30 - 29*241 = 1`)
    CM Endomorphism `[15 + 4i]`, Dual `[15 - 4i]`, Cayley-Hamilton & Canonical `E[241]` Splitting Theorem. -/
theorem j1728_split_prime_241_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi241 φ P + psi241d φ P = (30 : ℤ) • P) ∧
    (∀ P : G, psi241d φ (psi241 φ P) = (241 : ℤ) • P ∧ psi241 φ (psi241d φ P) = (241 : ℤ) • P) ∧
    (∀ P : G, psi241 φ (psi241 φ P) - (30 : ℤ) • psi241 φ P + (241 : ℤ) • P = 0) ∧
    (∀ P : G, psi241 φ P = 0 → (241 : ℤ) • P = 0) ∧
    (∀ P : G, psi241d φ P = 0 → (241 : ℤ) • P = 0) ∧
    (∀ P : G, psi241 φ P = 0 → psi241d φ P = 0 → P = 0) ∧
    (∀ P : G, (241 : ℤ) • P = 0 →
      let P1 := (233 : ℤ) • psi241d φ P
      let P2 := (233 : ℤ) • psi241 φ P
      P = P1 + P2 ∧ psi241 φ P1 = 0 ∧ psi241d φ P2 = 0 ∧
      (4 : ℤ) • φ P1 = (-15 : ℤ) • P1 ∧ (4 : ℤ) • φ P2 = (15 : ℤ) • P2) := by
  have htr : ∀ P : G, psi241 φ P + psi241d φ P = (30 : ℤ) • P := fun P => by
    unfold psi241 psi241d
    have htr_eq : (30 : ℤ) • P = (15 : ℤ) • P + (15 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi241d φ (psi241 φ P) = (241 : ℤ) • P := fun P => by
    unfold psi241d psi241
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (241 : ℤ) • P = (225 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi241 φ (psi241d φ P) = (241 : ℤ) • P := fun P => by
    unfold psi241 psi241d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (241 : ℤ) • P = (225 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi241 φ (psi241 φ P) - (30 : ℤ) • psi241 φ P + (241 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi241 φ P)
    rw [hnorm1 P] at h1
    calc psi241 φ (psi241 φ P) - (30 : ℤ) • psi241 φ P + (241 : ℤ) • P
        = (psi241 φ (psi241 φ P) + (241 : ℤ) • P) - (30 : ℤ) • psi241 φ P := by abel
      _ = (30 : ℤ) • psi241 φ P - (30 : ℤ) • psi241 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi241 φ P = 0 → (241 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi241d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi241d φ P = 0 → (241 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi241; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi241 φ P = 0 → psi241d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h241P : (241 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (30 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 233 * 30 - 29 * 241 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (233 * 30 - 29 * 241 : ℤ) • P := by congr 1
      _ = (233 : ℤ) • ((30 : ℤ) • P) - (29 : ℤ) • ((241 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h241P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h241P
  set P1 := (233 : ℤ) • psi241d φ P
  set P2 := (233 : ℤ) • psi241 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (233 * 30 : ℤ) = 1 + 29 * 241 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h241P, zsmul_zero, add_zero]
  have hk1 : psi241 φ P1 = 0 := by
    dsimp only [P1]; unfold psi241
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 233, mul_comm (4 : ℤ) 233,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (15 : ℤ) • psi241d φ P + (4 : ℤ) • φ (psi241d φ P) = psi241 φ (psi241d φ P) := rfl
    rw [this, hnorm2 P, h241P, zsmul_zero]
  have hk2 : psi241d φ P2 = 0 := by
    dsimp only [P2]; unfold psi241d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 233, mul_comm (4 : ℤ) 233,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (15 : ℤ) • psi241 φ P - (4 : ℤ) • φ (psi241 φ P) = psi241d φ (psi241 φ P) := rfl
    rw [this, hnorm1 P, h241P, zsmul_zero]
  have ha1 : (4 : ℤ) • φ P1 = (-15 : ℤ) • P1 := by
    unfold psi241 at hk1
    calc (4 : ℤ) • φ P1 = ((15 : ℤ) • P1 + (4 : ℤ) • φ P1) - (15 : ℤ) • P1 := by abel
      _ = 0 - (15 : ℤ) • P1 := by rw [hk1]
      _ = (-15 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (4 : ℤ) • φ P2 = (15 : ℤ) • P2 := by
    unfold psi241d at hk2
    calc (4 : ℤ) • φ P2 = (15 : ℤ) • P2 - ((15 : ℤ) • P2 - (4 : ℤ) • φ P2) := by abel
      _ = (15 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (15 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B84E_2
