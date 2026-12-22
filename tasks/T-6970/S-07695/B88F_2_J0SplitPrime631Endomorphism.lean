import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B88F_2

def psi631 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (29 : ℤ) • P + (14 : ℤ) • φ P

def psi631d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P - (14 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 631` (`631 = 29^2 - 29*14 + 14^2`, trace `44`, Bezout `588*44 - 41*631 = 1`)
    CM Endomorphism `[29 + 14ω]`, Dual `[15 - 14ω]`, Cayley-Hamilton & Canonical `E[631]` Splitting Theorem. -/
theorem j0_split_prime_631_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi631 φ P + psi631d φ P = (44 : ℤ) • P) ∧
    (∀ P : G, psi631d φ (psi631 φ P) = (631 : ℤ) • P ∧ psi631 φ (psi631d φ P) = (631 : ℤ) • P) ∧
    (∀ P : G, psi631 φ (psi631 φ P) - (44 : ℤ) • psi631 φ P + (631 : ℤ) • P = 0) ∧
    (∀ P : G, psi631 φ P = 0 → (631 : ℤ) • P = 0) ∧
    (∀ P : G, psi631d φ P = 0 → (631 : ℤ) • P = 0) ∧
    (∀ P : G, psi631 φ P = 0 → psi631d φ P = 0 → P = 0) ∧
    (∀ P : G, (631 : ℤ) • P = 0 →
      let P1 := (588 : ℤ) • psi631d φ P
      let P2 := (588 : ℤ) • psi631 φ P
      P = P1 + P2 ∧ psi631 φ P1 = 0 ∧ psi631d φ P2 = 0 ∧
      (14 : ℤ) • φ P1 = (-29 : ℤ) • P1 ∧ (14 : ℤ) • φ P2 = (15 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi631 φ P + psi631d φ P = (44 : ℤ) • P := fun P => by
    unfold psi631 psi631d
    have htr_eq : (44 : ℤ) • P = (29 : ℤ) • P + (15 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi631d φ (psi631 φ P) = (631 : ℤ) • P := fun P => by
    unfold psi631d psi631
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (631 : ℤ) • P = (435 : ℤ) • P + (196 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (406 : ℤ) • φ P = (210 : ℤ) • φ P + (196 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi631 φ (psi631d φ P) = (631 : ℤ) • P := fun P => by
    unfold psi631 psi631d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (631 : ℤ) • P = (435 : ℤ) • P + (196 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (406 : ℤ) • φ P = (210 : ℤ) • φ P + (196 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi631 φ (psi631 φ P) - (44 : ℤ) • psi631 φ P + (631 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi631 φ P)
    rw [hnorm1 P] at h1
    calc psi631 φ (psi631 φ P) - (44 : ℤ) • psi631 φ P + (631 : ℤ) • P
        = (psi631 φ (psi631 φ P) + (631 : ℤ) • P) - (44 : ℤ) • psi631 φ P := by abel
      _ = (44 : ℤ) • psi631 φ P - (44 : ℤ) • psi631 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi631 φ P = 0 → (631 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi631d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi631d φ P = 0 → (631 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi631; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi631 φ P = 0 → psi631d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h631P : (631 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (44 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 588 * 44 - 41 * 631 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (588 * 44 - 41 * 631 : ℤ) • P := by congr 1
      _ = (588 : ℤ) • ((44 : ℤ) • P) - (41 : ℤ) • ((631 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h631P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h631P
  set P1 := (588 : ℤ) • psi631d φ P
  set P2 := (588 : ℤ) • psi631 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (588 * 44 : ℤ) = 1 + 41 * 631 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h631P, zsmul_zero, add_zero]
  have hk1 : psi631 φ P1 = 0 := by
    dsimp only [P1]; unfold psi631
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (29 : ℤ) 588, mul_comm (14 : ℤ) 588,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (29 : ℤ) • psi631d φ P + (14 : ℤ) • φ (psi631d φ P) = psi631 φ (psi631d φ P) := rfl
    rw [this, hnorm2 P, h631P, zsmul_zero]
  have hk2 : psi631d φ P2 = 0 := by
    dsimp only [P2]; unfold psi631d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 588, mul_comm (14 : ℤ) 588,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (15 : ℤ) • psi631 φ P - (14 : ℤ) • φ (psi631 φ P) = psi631d φ (psi631 φ P) := rfl
    rw [this, hnorm1 P, h631P, zsmul_zero]
  have ha1 : (14 : ℤ) • φ P1 = (-29 : ℤ) • P1 := by
    unfold psi631 at hk1
    calc (14 : ℤ) • φ P1 = ((29 : ℤ) • P1 + (14 : ℤ) • φ P1) - (29 : ℤ) • P1 := by abel
      _ = 0 - (29 : ℤ) • P1 := by rw [hk1]
      _ = (-29 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (14 : ℤ) • φ P2 = (15 : ℤ) • P2 := by
    unfold psi631d at hk2
    calc (14 : ℤ) • φ P2 = (15 : ℤ) • P2 - ((15 : ℤ) • P2 - (14 : ℤ) • φ P2) := by abel
      _ = (15 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (15 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B88F_2
