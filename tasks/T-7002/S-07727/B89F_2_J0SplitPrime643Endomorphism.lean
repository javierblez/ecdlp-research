import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B89F_2

def psi643 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (29 : ℤ) • P + (11 : ℤ) • φ P

def psi643d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (18 : ℤ) • P - (11 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 643` (`643 = 29^2 - 29*11 + 11^2`, trace `47`, Bezout `301*47 - 22*643 = 1`)
    CM Endomorphism `[29 + 11ω]`, Dual `[18 - 11ω]`, Cayley-Hamilton & Canonical `E[643]` Splitting Theorem. -/
theorem j0_split_prime_643_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi643 φ P + psi643d φ P = (47 : ℤ) • P) ∧
    (∀ P : G, psi643d φ (psi643 φ P) = (643 : ℤ) • P ∧ psi643 φ (psi643d φ P) = (643 : ℤ) • P) ∧
    (∀ P : G, psi643 φ (psi643 φ P) - (47 : ℤ) • psi643 φ P + (643 : ℤ) • P = 0) ∧
    (∀ P : G, psi643 φ P = 0 → (643 : ℤ) • P = 0) ∧
    (∀ P : G, psi643d φ P = 0 → (643 : ℤ) • P = 0) ∧
    (∀ P : G, psi643 φ P = 0 → psi643d φ P = 0 → P = 0) ∧
    (∀ P : G, (643 : ℤ) • P = 0 →
      let P1 := (301 : ℤ) • psi643d φ P
      let P2 := (301 : ℤ) • psi643 φ P
      P = P1 + P2 ∧ psi643 φ P1 = 0 ∧ psi643d φ P2 = 0 ∧
      (11 : ℤ) • φ P1 = (-29 : ℤ) • P1 ∧ (11 : ℤ) • φ P2 = (18 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi643 φ P + psi643d φ P = (47 : ℤ) • P := fun P => by
    unfold psi643 psi643d
    have htr_eq : (47 : ℤ) • P = (29 : ℤ) • P + (18 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi643d φ (psi643 φ P) = (643 : ℤ) • P := fun P => by
    unfold psi643d psi643
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (643 : ℤ) • P = (522 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (319 : ℤ) • φ P = (198 : ℤ) • φ P + (121 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi643 φ (psi643d φ P) = (643 : ℤ) • P := fun P => by
    unfold psi643 psi643d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (643 : ℤ) • P = (522 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (319 : ℤ) • φ P = (198 : ℤ) • φ P + (121 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi643 φ (psi643 φ P) - (47 : ℤ) • psi643 φ P + (643 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi643 φ P)
    rw [hnorm1 P] at h1
    calc psi643 φ (psi643 φ P) - (47 : ℤ) • psi643 φ P + (643 : ℤ) • P
        = (psi643 φ (psi643 φ P) + (643 : ℤ) • P) - (47 : ℤ) • psi643 φ P := by abel
      _ = (47 : ℤ) • psi643 φ P - (47 : ℤ) • psi643 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi643 φ P = 0 → (643 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi643d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi643d φ P = 0 → (643 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi643; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi643 φ P = 0 → psi643d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h643P : (643 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (47 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 301 * 47 - 22 * 643 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (301 * 47 - 22 * 643 : ℤ) • P := by congr 1
      _ = (301 : ℤ) • ((47 : ℤ) • P) - (22 : ℤ) • ((643 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h643P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h643P
  set P1 := (301 : ℤ) • psi643d φ P
  set P2 := (301 : ℤ) • psi643 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (301 * 47 : ℤ) = 1 + 22 * 643 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h643P, zsmul_zero, add_zero]
  have hk1 : psi643 φ P1 = 0 := by
    dsimp only [P1]; unfold psi643
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (29 : ℤ) 301, mul_comm (11 : ℤ) 301,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (29 : ℤ) • psi643d φ P + (11 : ℤ) • φ (psi643d φ P) = psi643 φ (psi643d φ P) := rfl
    rw [this, hnorm2 P, h643P, zsmul_zero]
  have hk2 : psi643d φ P2 = 0 := by
    dsimp only [P2]; unfold psi643d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (18 : ℤ) 301, mul_comm (11 : ℤ) 301,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (18 : ℤ) • psi643 φ P - (11 : ℤ) • φ (psi643 φ P) = psi643d φ (psi643 φ P) := rfl
    rw [this, hnorm1 P, h643P, zsmul_zero]
  have ha1 : (11 : ℤ) • φ P1 = (-29 : ℤ) • P1 := by
    unfold psi643 at hk1
    calc (11 : ℤ) • φ P1 = ((29 : ℤ) • P1 + (11 : ℤ) • φ P1) - (29 : ℤ) • P1 := by abel
      _ = 0 - (29 : ℤ) • P1 := by rw [hk1]
      _ = (-29 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (11 : ℤ) • φ P2 = (18 : ℤ) • P2 := by
    unfold psi643d at hk2
    calc (11 : ℤ) • φ P2 = (18 : ℤ) • P2 - ((18 : ℤ) • P2 - (11 : ℤ) • φ P2) := by abel
      _ = (18 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (18 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B89F_2
