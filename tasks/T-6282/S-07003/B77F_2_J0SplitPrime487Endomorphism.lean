import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B77F_2

def psi487 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (23 : ℤ) • P + (2 : ℤ) • φ P

def psi487d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (21 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 487` (`487 = 23^2 - 23*2 + 2^2`, trace `44`, Bezout `321*44 - 29*487 = 1`)
    CM Endomorphism `[23 + 2ω]`, Dual `[21 - 2ω]`, Cayley-Hamilton & Canonical `E[487]` Splitting Theorem. -/
theorem j0_split_prime_487_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi487 φ P + psi487d φ P = (44 : ℤ) • P) ∧
    (∀ P : G, psi487d φ (psi487 φ P) = (487 : ℤ) • P ∧ psi487 φ (psi487d φ P) = (487 : ℤ) • P) ∧
    (∀ P : G, psi487 φ (psi487 φ P) - (44 : ℤ) • psi487 φ P + (487 : ℤ) • P = 0) ∧
    (∀ P : G, psi487 φ P = 0 → (487 : ℤ) • P = 0) ∧
    (∀ P : G, psi487d φ P = 0 → (487 : ℤ) • P = 0) ∧
    (∀ P : G, psi487 φ P = 0 → psi487d φ P = 0 → P = 0) ∧
    (∀ P : G, (487 : ℤ) • P = 0 →
      let P1 := (321 : ℤ) • psi487d φ P
      let P2 := (321 : ℤ) • psi487 φ P
      P = P1 + P2 ∧ psi487 φ P1 = 0 ∧ psi487d φ P2 = 0 ∧
      (2 : ℤ) • φ P1 = (-23 : ℤ) • P1 ∧ (2 : ℤ) • φ P2 = (21 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi487 φ P + psi487d φ P = (44 : ℤ) • P := fun P => by
    unfold psi487 psi487d
    have htr_eq : (44 : ℤ) • P = (23 : ℤ) • P + (21 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi487d φ (psi487 φ P) = (487 : ℤ) • P := fun P => by
    unfold psi487d psi487
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (487 : ℤ) • P = (483 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (46 : ℤ) • φ P = (42 : ℤ) • φ P + (4 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi487 φ (psi487d φ P) = (487 : ℤ) • P := fun P => by
    unfold psi487 psi487d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (487 : ℤ) • P = (483 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (46 : ℤ) • φ P = (42 : ℤ) • φ P + (4 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi487 φ (psi487 φ P) - (44 : ℤ) • psi487 φ P + (487 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi487 φ P)
    rw [hnorm1 P] at h1
    calc psi487 φ (psi487 φ P) - (44 : ℤ) • psi487 φ P + (487 : ℤ) • P
        = (psi487 φ (psi487 φ P) + (487 : ℤ) • P) - (44 : ℤ) • psi487 φ P := by abel
      _ = (44 : ℤ) • psi487 φ P - (44 : ℤ) • psi487 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi487 φ P = 0 → (487 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi487d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi487d φ P = 0 → (487 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi487; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi487 φ P = 0 → psi487d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h487P : (487 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (44 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 321 * 44 - 29 * 487 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (321 * 44 - 29 * 487 : ℤ) • P := by rw [hbez]
      _ = (321 : ℤ) • ((44 : ℤ) • P) - (29 : ℤ) • ((487 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h487P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h487P
  set P1 := (321 : ℤ) • psi487d φ P
  set P2 := (321 : ℤ) • psi487 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (321 * 44 : ℤ) = 1 + 29 * 487 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h487P, zsmul_zero, add_zero]
  have hk1 : psi487 φ P1 = 0 := by
    dsimp only [P1]; unfold psi487
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (23 : ℤ) 321, mul_comm (2 : ℤ) 321,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (23 : ℤ) • psi487d φ P + (2 : ℤ) • φ (psi487d φ P) = psi487 φ (psi487d φ P) := rfl
    rw [this, hnorm2 P, h487P, zsmul_zero]
  have hk2 : psi487d φ P2 = 0 := by
    dsimp only [P2]; unfold psi487d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (21 : ℤ) 321, mul_comm (2 : ℤ) 321,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (21 : ℤ) • psi487 φ P - (2 : ℤ) • φ (psi487 φ P) = psi487d φ (psi487 φ P) := rfl
    rw [this, hnorm1 P, h487P, zsmul_zero]
  have ha1 : (2 : ℤ) • φ P1 = (-23 : ℤ) • P1 := by
    unfold psi487 at hk1
    calc (2 : ℤ) • φ P1 = ((23 : ℤ) • P1 + (2 : ℤ) • φ P1) - (23 : ℤ) • P1 := by abel
      _ = 0 - (23 : ℤ) • P1 := by rw [hk1]
      _ = (-23 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (2 : ℤ) • φ P2 = (21 : ℤ) • P2 := by
    unfold psi487d at hk2
    calc (2 : ℤ) • φ P2 = (21 : ℤ) • P2 - ((21 : ℤ) • P2 - (2 : ℤ) • φ P2) := by abel
      _ = (21 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (21 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B77F_2
