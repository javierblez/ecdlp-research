import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B85F_2

def psi607 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P + (3 : ℤ) • φ P

def psi607d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (23 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 607` (`607 = 26^2 - 26*3 + 3^2`, trace `49`, Bezout `223*49 - 18*607 = 1`)
    CM Endomorphism `[26 + 3ω]`, Dual `[23 - 3ω]`, Cayley-Hamilton & Canonical `E[607]` Splitting Theorem. -/
theorem j0_split_prime_607_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi607 φ P + psi607d φ P = (49 : ℤ) • P) ∧
    (∀ P : G, psi607d φ (psi607 φ P) = (607 : ℤ) • P ∧ psi607 φ (psi607d φ P) = (607 : ℤ) • P) ∧
    (∀ P : G, psi607 φ (psi607 φ P) - (49 : ℤ) • psi607 φ P + (607 : ℤ) • P = 0) ∧
    (∀ P : G, psi607 φ P = 0 → (607 : ℤ) • P = 0) ∧
    (∀ P : G, psi607d φ P = 0 → (607 : ℤ) • P = 0) ∧
    (∀ P : G, psi607 φ P = 0 → psi607d φ P = 0 → P = 0) ∧
    (∀ P : G, (607 : ℤ) • P = 0 →
      let P1 := (223 : ℤ) • psi607d φ P
      let P2 := (223 : ℤ) • psi607 φ P
      P = P1 + P2 ∧ psi607 φ P1 = 0 ∧ psi607d φ P2 = 0 ∧
      (3 : ℤ) • φ P1 = (-26 : ℤ) • P1 ∧ (3 : ℤ) • φ P2 = (23 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi607 φ P + psi607d φ P = (49 : ℤ) • P := fun P => by
    unfold psi607 psi607d
    have htr_eq : (49 : ℤ) • P = (26 : ℤ) • P + (23 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi607d φ (psi607 φ P) = (607 : ℤ) • P := fun P => by
    unfold psi607d psi607
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (607 : ℤ) • P = (598 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (78 : ℤ) • φ P = (69 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi607 φ (psi607d φ P) = (607 : ℤ) • P := fun P => by
    unfold psi607 psi607d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (607 : ℤ) • P = (598 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (78 : ℤ) • φ P = (69 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi607 φ (psi607 φ P) - (49 : ℤ) • psi607 φ P + (607 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi607 φ P)
    rw [hnorm1 P] at h1
    calc psi607 φ (psi607 φ P) - (49 : ℤ) • psi607 φ P + (607 : ℤ) • P
        = (psi607 φ (psi607 φ P) + (607 : ℤ) • P) - (49 : ℤ) • psi607 φ P := by abel
      _ = (49 : ℤ) • psi607 φ P - (49 : ℤ) • psi607 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi607 φ P = 0 → (607 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi607d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi607d φ P = 0 → (607 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi607; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi607 φ P = 0 → psi607d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h607P : (607 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (49 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 223 * 49 - 18 * 607 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (223 * 49 - 18 * 607 : ℤ) • P := by congr 1
      _ = (223 : ℤ) • ((49 : ℤ) • P) - (18 : ℤ) • ((607 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h607P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h607P
  set P1 := (223 : ℤ) • psi607d φ P
  set P2 := (223 : ℤ) • psi607 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (223 * 49 : ℤ) = 1 + 18 * 607 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h607P, zsmul_zero, add_zero]
  have hk1 : psi607 φ P1 = 0 := by
    dsimp only [P1]; unfold psi607
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 223, mul_comm (3 : ℤ) 223,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (26 : ℤ) • psi607d φ P + (3 : ℤ) • φ (psi607d φ P) = psi607 φ (psi607d φ P) := rfl
    rw [this, hnorm2 P, h607P, zsmul_zero]
  have hk2 : psi607d φ P2 = 0 := by
    dsimp only [P2]; unfold psi607d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (23 : ℤ) 223, mul_comm (3 : ℤ) 223,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (23 : ℤ) • psi607 φ P - (3 : ℤ) • φ (psi607 φ P) = psi607d φ (psi607 φ P) := rfl
    rw [this, hnorm1 P, h607P, zsmul_zero]
  have ha1 : (3 : ℤ) • φ P1 = (-26 : ℤ) • P1 := by
    unfold psi607 at hk1
    calc (3 : ℤ) • φ P1 = ((26 : ℤ) • P1 + (3 : ℤ) • φ P1) - (26 : ℤ) • P1 := by abel
      _ = 0 - (26 : ℤ) • P1 := by rw [hk1]
      _ = (-26 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (3 : ℤ) • φ P2 = (23 : ℤ) • P2 := by
    unfold psi607d at hk2
    calc (3 : ℤ) • φ P2 = (23 : ℤ) • P2 - ((23 : ℤ) • P2 - (3 : ℤ) • φ P2) := by abel
      _ = (23 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (23 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B85F_2
