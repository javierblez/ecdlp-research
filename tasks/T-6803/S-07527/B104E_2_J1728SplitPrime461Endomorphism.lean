import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B104E_2

def psi461 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (10 : ℤ) • φ P

def psi461d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P - (10 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 461` (`461 = 19^2 + 10^2`, trace `38`, Bezout `182*38 - 15*461 = 1`)
    CM Endomorphism `[19 + 10i]`, Dual `[19 - 10i]`, Cayley-Hamilton & Canonical `E[461]` Splitting Theorem. -/
theorem j1728_split_prime_461_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi461 φ P + psi461d φ P = (38 : ℤ) • P) ∧
    (∀ P : G, psi461d φ (psi461 φ P) = (461 : ℤ) • P ∧ psi461 φ (psi461d φ P) = (461 : ℤ) • P) ∧
    (∀ P : G, psi461 φ (psi461 φ P) - (38 : ℤ) • psi461 φ P + (461 : ℤ) • P = 0) ∧
    (∀ P : G, psi461 φ P = 0 → (461 : ℤ) • P = 0) ∧
    (∀ P : G, psi461d φ P = 0 → (461 : ℤ) • P = 0) ∧
    (∀ P : G, psi461 φ P = 0 → psi461d φ P = 0 → P = 0) ∧
    (∀ P : G, (461 : ℤ) • P = 0 →
      let P1 := (182 : ℤ) • psi461d φ P
      let P2 := (182 : ℤ) • psi461 φ P
      P = P1 + P2 ∧ psi461 φ P1 = 0 ∧ psi461d φ P2 = 0 ∧
      (10 : ℤ) • φ P1 = (-19 : ℤ) • P1 ∧ (10 : ℤ) • φ P2 = (19 : ℤ) • P2) := by
  have htr : ∀ P : G, psi461 φ P + psi461d φ P = (38 : ℤ) • P := fun P => by
    unfold psi461 psi461d
    have htr_eq : (38 : ℤ) • P = (19 : ℤ) • P + (19 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi461d φ (psi461 φ P) = (461 : ℤ) • P := fun P => by
    unfold psi461d psi461
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (461 : ℤ) • P = (361 : ℤ) • P + (100 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi461 φ (psi461d φ P) = (461 : ℤ) • P := fun P => by
    unfold psi461 psi461d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (461 : ℤ) • P = (361 : ℤ) • P + (100 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi461 φ (psi461 φ P) - (38 : ℤ) • psi461 φ P + (461 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi461 φ P)
    rw [hnorm1 P] at h1
    calc psi461 φ (psi461 φ P) - (38 : ℤ) • psi461 φ P + (461 : ℤ) • P
        = (psi461 φ (psi461 φ P) + (461 : ℤ) • P) - (38 : ℤ) • psi461 φ P := by abel
      _ = (38 : ℤ) • psi461 φ P - (38 : ℤ) • psi461 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi461 φ P = 0 → (461 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi461d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi461d φ P = 0 → (461 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi461; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi461 φ P = 0 → psi461d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h461P : (461 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (38 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 182 * 38 - 15 * 461 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (182 * 38 - 15 * 461 : ℤ) • P := by congr 1
      _ = (182 : ℤ) • ((38 : ℤ) • P) - (15 : ℤ) • ((461 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h461P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h461P
  set P1 := (182 : ℤ) • psi461d φ P
  set P2 := (182 : ℤ) • psi461 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (182 * 38 : ℤ) = 1 + 15 * 461 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h461P, zsmul_zero, add_zero]
  have hk1 : psi461 φ P1 = 0 := by
    dsimp only [P1]; unfold psi461
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 182, mul_comm (10 : ℤ) 182,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (19 : ℤ) • psi461d φ P + (10 : ℤ) • φ (psi461d φ P) = psi461 φ (psi461d φ P) := rfl
    rw [this, hnorm2 P, h461P, zsmul_zero]
  have hk2 : psi461d φ P2 = 0 := by
    dsimp only [P2]; unfold psi461d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 182, mul_comm (10 : ℤ) 182,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (19 : ℤ) • psi461 φ P - (10 : ℤ) • φ (psi461 φ P) = psi461d φ (psi461 φ P) := rfl
    rw [this, hnorm1 P, h461P, zsmul_zero]
  have ha1 : (10 : ℤ) • φ P1 = (-19 : ℤ) • P1 := by
    unfold psi461 at hk1
    calc (10 : ℤ) • φ P1 = ((19 : ℤ) • P1 + (10 : ℤ) • φ P1) - (19 : ℤ) • P1 := by abel
      _ = 0 - (19 : ℤ) • P1 := by rw [hk1]
      _ = (-19 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (10 : ℤ) • φ P2 = (19 : ℤ) • P2 := by
    unfold psi461d at hk2
    calc (10 : ℤ) • φ P2 = (19 : ℤ) • P2 - ((19 : ℤ) • P2 - (10 : ℤ) • φ P2) := by abel
      _ = (19 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (19 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B104E_2
