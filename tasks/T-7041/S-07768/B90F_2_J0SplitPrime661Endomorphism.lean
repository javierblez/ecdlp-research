import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B90F_2

def psi661 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (29 : ℤ) • P + (9 : ℤ) • φ P

def psi661d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P - (9 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 661` (`661 = 29^2 - 29*9 + 9^2`, trace `49`, Bezout `27*49 - 2*661 = 1`)
    CM Endomorphism `[29 + 9ω]`, Dual `[20 - 9ω]`, Cayley-Hamilton & Canonical `E[661]` Splitting Theorem. -/
theorem j0_split_prime_661_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi661 φ P + psi661d φ P = (49 : ℤ) • P) ∧
    (∀ P : G, psi661d φ (psi661 φ P) = (661 : ℤ) • P ∧ psi661 φ (psi661d φ P) = (661 : ℤ) • P) ∧
    (∀ P : G, psi661 φ (psi661 φ P) - (49 : ℤ) • psi661 φ P + (661 : ℤ) • P = 0) ∧
    (∀ P : G, psi661 φ P = 0 → (661 : ℤ) • P = 0) ∧
    (∀ P : G, psi661d φ P = 0 → (661 : ℤ) • P = 0) ∧
    (∀ P : G, psi661 φ P = 0 → psi661d φ P = 0 → P = 0) ∧
    (∀ P : G, (661 : ℤ) • P = 0 →
      let P1 := (27 : ℤ) • psi661d φ P
      let P2 := (27 : ℤ) • psi661 φ P
      P = P1 + P2 ∧ psi661 φ P1 = 0 ∧ psi661d φ P2 = 0 ∧
      (9 : ℤ) • φ P1 = (-29 : ℤ) • P1 ∧ (9 : ℤ) • φ P2 = (20 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi661 φ P + psi661d φ P = (49 : ℤ) • P := fun P => by
    unfold psi661 psi661d
    have htr_eq : (49 : ℤ) • P = (29 : ℤ) • P + (20 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi661d φ (psi661 φ P) = (661 : ℤ) • P := fun P => by
    unfold psi661d psi661
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (661 : ℤ) • P = (580 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (261 : ℤ) • φ P = (180 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi661 φ (psi661d φ P) = (661 : ℤ) • P := fun P => by
    unfold psi661 psi661d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (661 : ℤ) • P = (580 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (261 : ℤ) • φ P = (180 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi661 φ (psi661 φ P) - (49 : ℤ) • psi661 φ P + (661 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi661 φ P)
    rw [hnorm1 P] at h1
    calc psi661 φ (psi661 φ P) - (49 : ℤ) • psi661 φ P + (661 : ℤ) • P
        = (psi661 φ (psi661 φ P) + (661 : ℤ) • P) - (49 : ℤ) • psi661 φ P := by abel
      _ = (49 : ℤ) • psi661 φ P - (49 : ℤ) • psi661 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi661 φ P = 0 → (661 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi661d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi661d φ P = 0 → (661 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi661; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi661 φ P = 0 → psi661d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h661P : (661 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (49 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 27 * 49 - 2 * 661 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (27 * 49 - 2 * 661 : ℤ) • P := by congr 1
      _ = (27 : ℤ) • ((49 : ℤ) • P) - (2 : ℤ) • ((661 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h661P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h661P
  set P1 := (27 : ℤ) • psi661d φ P
  set P2 := (27 : ℤ) • psi661 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (27 * 49 : ℤ) = 1 + 2 * 661 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h661P, zsmul_zero, add_zero]
  have hk1 : psi661 φ P1 = 0 := by
    dsimp only [P1]; unfold psi661
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (29 : ℤ) 27, mul_comm (9 : ℤ) 27,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (29 : ℤ) • psi661d φ P + (9 : ℤ) • φ (psi661d φ P) = psi661 φ (psi661d φ P) := rfl
    rw [this, hnorm2 P, h661P, zsmul_zero]
  have hk2 : psi661d φ P2 = 0 := by
    dsimp only [P2]; unfold psi661d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 27, mul_comm (9 : ℤ) 27,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (20 : ℤ) • psi661 φ P - (9 : ℤ) • φ (psi661 φ P) = psi661d φ (psi661 φ P) := rfl
    rw [this, hnorm1 P, h661P, zsmul_zero]
  have ha1 : (9 : ℤ) • φ P1 = (-29 : ℤ) • P1 := by
    unfold psi661 at hk1
    calc (9 : ℤ) • φ P1 = ((29 : ℤ) • P1 + (9 : ℤ) • φ P1) - (29 : ℤ) • P1 := by abel
      _ = 0 - (29 : ℤ) • P1 := by rw [hk1]
      _ = (-29 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (9 : ℤ) • φ P2 = (20 : ℤ) • P2 := by
    unfold psi661d at hk2
    calc (9 : ℤ) • φ P2 = (20 : ℤ) • P2 - ((20 : ℤ) • P2 - (9 : ℤ) • φ P2) := by abel
      _ = (20 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (20 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B90F_2
