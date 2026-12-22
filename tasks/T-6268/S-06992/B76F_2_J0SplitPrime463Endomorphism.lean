import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B76F_2

def psi463 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P + (1 : ℤ) • φ P

def psi463d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (21 : ℤ) • P - (1 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 463` (`463 = 22^2 - 22*1 + 1^2`, trace `43`, Bezout `140*43 - 13*463 = 1`)
    CM Endomorphism `[22 + 1ω]`, Dual `[21 - 1ω]`, Cayley-Hamilton & Canonical `E[463]` Splitting Theorem. -/
theorem j0_split_prime_463_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi463 φ P + psi463d φ P = (43 : ℤ) • P) ∧
    (∀ P : G, psi463d φ (psi463 φ P) = (463 : ℤ) • P ∧ psi463 φ (psi463d φ P) = (463 : ℤ) • P) ∧
    (∀ P : G, psi463 φ (psi463 φ P) - (43 : ℤ) • psi463 φ P + (463 : ℤ) • P = 0) ∧
    (∀ P : G, psi463 φ P = 0 → (463 : ℤ) • P = 0) ∧
    (∀ P : G, psi463d φ P = 0 → (463 : ℤ) • P = 0) ∧
    (∀ P : G, psi463 φ P = 0 → psi463d φ P = 0 → P = 0) ∧
    (∀ P : G, (463 : ℤ) • P = 0 →
      let P1 := (140 : ℤ) • psi463d φ P
      let P2 := (140 : ℤ) • psi463 φ P
      P = P1 + P2 ∧ psi463 φ P1 = 0 ∧ psi463d φ P2 = 0 ∧
      (1 : ℤ) • φ P1 = (-22 : ℤ) • P1 ∧ (1 : ℤ) • φ P2 = (21 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi463 φ P + psi463d φ P = (43 : ℤ) • P := fun P => by
    unfold psi463 psi463d
    have htr_eq : (43 : ℤ) • P = (22 : ℤ) • P + (21 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi463d φ (psi463 φ P) = (463 : ℤ) • P := fun P => by
    unfold psi463d psi463
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (463 : ℤ) • P = (462 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (22 : ℤ) • φ P = (21 : ℤ) • φ P + (1 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi463 φ (psi463d φ P) = (463 : ℤ) • P := fun P => by
    unfold psi463 psi463d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (463 : ℤ) • P = (462 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (22 : ℤ) • φ P = (21 : ℤ) • φ P + (1 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi463 φ (psi463 φ P) - (43 : ℤ) • psi463 φ P + (463 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi463 φ P)
    rw [hnorm1 P] at h1
    calc psi463 φ (psi463 φ P) - (43 : ℤ) • psi463 φ P + (463 : ℤ) • P
        = (psi463 φ (psi463 φ P) + (463 : ℤ) • P) - (43 : ℤ) • psi463 φ P := by abel
      _ = (43 : ℤ) • psi463 φ P - (43 : ℤ) • psi463 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi463 φ P = 0 → (463 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi463d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi463d φ P = 0 → (463 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi463; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi463 φ P = 0 → psi463d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h463P : (463 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (43 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 140 * 43 - 13 * 463 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (140 * 43 - 13 * 463 : ℤ) • P := by rw [hbez]
      _ = (140 : ℤ) • ((43 : ℤ) • P) - (13 : ℤ) • ((463 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h463P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h463P
  set P1 := (140 : ℤ) • psi463d φ P
  set P2 := (140 : ℤ) • psi463 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (140 * 43 : ℤ) = 1 + 13 * 463 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h463P, zsmul_zero, add_zero]
  have hk1 : psi463 φ P1 = 0 := by
    dsimp only [P1]; unfold psi463
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 140, mul_comm (1 : ℤ) 140,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (22 : ℤ) • psi463d φ P + (1 : ℤ) • φ (psi463d φ P) = psi463 φ (psi463d φ P) := rfl
    rw [this, hnorm2 P, h463P, zsmul_zero]
  have hk2 : psi463d φ P2 = 0 := by
    dsimp only [P2]; unfold psi463d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (21 : ℤ) 140, mul_comm (1 : ℤ) 140,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (21 : ℤ) • psi463 φ P - (1 : ℤ) • φ (psi463 φ P) = psi463d φ (psi463 φ P) := rfl
    rw [this, hnorm1 P, h463P, zsmul_zero]
  have ha1 : (1 : ℤ) • φ P1 = (-22 : ℤ) • P1 := by
    unfold psi463 at hk1
    calc (1 : ℤ) • φ P1 = ((22 : ℤ) • P1 + (1 : ℤ) • φ P1) - (22 : ℤ) • P1 := by abel
      _ = 0 - (22 : ℤ) • P1 := by rw [hk1]
      _ = (-22 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (1 : ℤ) • φ P2 = (21 : ℤ) • P2 := by
    unfold psi463d at hk2
    calc (1 : ℤ) • φ P2 = (21 : ℤ) • P2 - ((21 : ℤ) • P2 - (1 : ℤ) • φ P2) := by abel
      _ = (21 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (21 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B76F_2
