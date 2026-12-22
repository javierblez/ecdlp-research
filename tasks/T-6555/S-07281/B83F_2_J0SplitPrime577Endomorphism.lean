import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B83F_2

def psi577 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (27 : ℤ) • P + (8 : ℤ) • φ P

def psi577d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P - (8 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 577` (`577 = 27^2 - 27*8 + 8^2`, trace `46`, Bezout `138*46 - 11*577 = 1`)
    CM Endomorphism `[27 + 8ω]`, Dual `[19 - 8ω]`, Cayley-Hamilton & Canonical `E[577]` Splitting Theorem. -/
theorem j0_split_prime_577_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi577 φ P + psi577d φ P = (46 : ℤ) • P) ∧
    (∀ P : G, psi577d φ (psi577 φ P) = (577 : ℤ) • P ∧ psi577 φ (psi577d φ P) = (577 : ℤ) • P) ∧
    (∀ P : G, psi577 φ (psi577 φ P) - (46 : ℤ) • psi577 φ P + (577 : ℤ) • P = 0) ∧
    (∀ P : G, psi577 φ P = 0 → (577 : ℤ) • P = 0) ∧
    (∀ P : G, psi577d φ P = 0 → (577 : ℤ) • P = 0) ∧
    (∀ P : G, psi577 φ P = 0 → psi577d φ P = 0 → P = 0) ∧
    (∀ P : G, (577 : ℤ) • P = 0 →
      let P1 := (138 : ℤ) • psi577d φ P
      let P2 := (138 : ℤ) • psi577 φ P
      P = P1 + P2 ∧ psi577 φ P1 = 0 ∧ psi577d φ P2 = 0 ∧
      (8 : ℤ) • φ P1 = (-27 : ℤ) • P1 ∧ (8 : ℤ) • φ P2 = (19 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi577 φ P + psi577d φ P = (46 : ℤ) • P := fun P => by
    unfold psi577 psi577d
    have htr_eq : (46 : ℤ) • P = (27 : ℤ) • P + (19 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi577d φ (psi577 φ P) = (577 : ℤ) • P := fun P => by
    unfold psi577d psi577
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (577 : ℤ) • P = (513 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (216 : ℤ) • φ P = (152 : ℤ) • φ P + (64 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi577 φ (psi577d φ P) = (577 : ℤ) • P := fun P => by
    unfold psi577 psi577d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (577 : ℤ) • P = (513 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (216 : ℤ) • φ P = (152 : ℤ) • φ P + (64 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi577 φ (psi577 φ P) - (46 : ℤ) • psi577 φ P + (577 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi577 φ P)
    rw [hnorm1 P] at h1
    calc psi577 φ (psi577 φ P) - (46 : ℤ) • psi577 φ P + (577 : ℤ) • P
        = (psi577 φ (psi577 φ P) + (577 : ℤ) • P) - (46 : ℤ) • psi577 φ P := by abel
      _ = (46 : ℤ) • psi577 φ P - (46 : ℤ) • psi577 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi577 φ P = 0 → (577 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi577d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi577d φ P = 0 → (577 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi577; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi577 φ P = 0 → psi577d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h577P : (577 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (46 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 138 * 46 - 11 * 577 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (138 * 46 - 11 * 577 : ℤ) • P := by congr 1
      _ = (138 : ℤ) • ((46 : ℤ) • P) - (11 : ℤ) • ((577 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h577P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h577P
  set P1 := (138 : ℤ) • psi577d φ P
  set P2 := (138 : ℤ) • psi577 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (138 * 46 : ℤ) = 1 + 11 * 577 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h577P, zsmul_zero, add_zero]
  have hk1 : psi577 φ P1 = 0 := by
    dsimp only [P1]; unfold psi577
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (27 : ℤ) 138, mul_comm (8 : ℤ) 138,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (27 : ℤ) • psi577d φ P + (8 : ℤ) • φ (psi577d φ P) = psi577 φ (psi577d φ P) := rfl
    rw [this, hnorm2 P, h577P, zsmul_zero]
  have hk2 : psi577d φ P2 = 0 := by
    dsimp only [P2]; unfold psi577d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 138, mul_comm (8 : ℤ) 138,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (19 : ℤ) • psi577 φ P - (8 : ℤ) • φ (psi577 φ P) = psi577d φ (psi577 φ P) := rfl
    rw [this, hnorm1 P, h577P, zsmul_zero]
  have ha1 : (8 : ℤ) • φ P1 = (-27 : ℤ) • P1 := by
    unfold psi577 at hk1
    calc (8 : ℤ) • φ P1 = ((27 : ℤ) • P1 + (8 : ℤ) • φ P1) - (27 : ℤ) • P1 := by abel
      _ = 0 - (27 : ℤ) • P1 := by rw [hk1]
      _ = (-27 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (8 : ℤ) • φ P2 = (19 : ℤ) • P2 := by
    unfold psi577d at hk2
    calc (8 : ℤ) • φ P2 = (19 : ℤ) • P2 - ((19 : ℤ) • P2 - (8 : ℤ) • φ P2) := by abel
      _ = (19 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (19 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B83F_2
