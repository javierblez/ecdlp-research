import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B81F_2

def psi547 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (27 : ℤ) • P + (13 : ℤ) • φ P

def psi547d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P - (13 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 547` (`547 = 27^2 - 27*13 + 13^2`, trace `41`, Bezout `507*41 - 38*547 = 1`)
    CM Endomorphism `[27 + 13ω]`, Dual `[14 - 13ω]`, Cayley-Hamilton & Canonical `E[547]` Splitting Theorem. -/
theorem j0_split_prime_547_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi547 φ P + psi547d φ P = (41 : ℤ) • P) ∧
    (∀ P : G, psi547d φ (psi547 φ P) = (547 : ℤ) • P ∧ psi547 φ (psi547d φ P) = (547 : ℤ) • P) ∧
    (∀ P : G, psi547 φ (psi547 φ P) - (41 : ℤ) • psi547 φ P + (547 : ℤ) • P = 0) ∧
    (∀ P : G, psi547 φ P = 0 → (547 : ℤ) • P = 0) ∧
    (∀ P : G, psi547d φ P = 0 → (547 : ℤ) • P = 0) ∧
    (∀ P : G, psi547 φ P = 0 → psi547d φ P = 0 → P = 0) ∧
    (∀ P : G, (547 : ℤ) • P = 0 →
      let P1 := (507 : ℤ) • psi547d φ P
      let P2 := (507 : ℤ) • psi547 φ P
      P = P1 + P2 ∧ psi547 φ P1 = 0 ∧ psi547d φ P2 = 0 ∧
      (13 : ℤ) • φ P1 = (-27 : ℤ) • P1 ∧ (13 : ℤ) • φ P2 = (14 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi547 φ P + psi547d φ P = (41 : ℤ) • P := fun P => by
    unfold psi547 psi547d
    have htr_eq : (41 : ℤ) • P = (27 : ℤ) • P + (14 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi547d φ (psi547 φ P) = (547 : ℤ) • P := fun P => by
    unfold psi547d psi547
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (547 : ℤ) • P = (378 : ℤ) • P + (169 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (351 : ℤ) • φ P = (182 : ℤ) • φ P + (169 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi547 φ (psi547d φ P) = (547 : ℤ) • P := fun P => by
    unfold psi547 psi547d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (547 : ℤ) • P = (378 : ℤ) • P + (169 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (351 : ℤ) • φ P = (182 : ℤ) • φ P + (169 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi547 φ (psi547 φ P) - (41 : ℤ) • psi547 φ P + (547 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi547 φ P)
    rw [hnorm1 P] at h1
    calc psi547 φ (psi547 φ P) - (41 : ℤ) • psi547 φ P + (547 : ℤ) • P
        = (psi547 φ (psi547 φ P) + (547 : ℤ) • P) - (41 : ℤ) • psi547 φ P := by abel
      _ = (41 : ℤ) • psi547 φ P - (41 : ℤ) • psi547 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi547 φ P = 0 → (547 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi547d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi547d φ P = 0 → (547 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi547; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi547 φ P = 0 → psi547d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h547P : (547 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (41 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 507 * 41 - 38 * 547 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (507 * 41 - 38 * 547 : ℤ) • P := by rw [hbez]
      _ = (507 : ℤ) • ((41 : ℤ) • P) - (38 : ℤ) • ((547 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h547P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h547P
  set P1 := (507 : ℤ) • psi547d φ P
  set P2 := (507 : ℤ) • psi547 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (507 * 41 : ℤ) = 1 + 38 * 547 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h547P, zsmul_zero, add_zero]
  have hk1 : psi547 φ P1 = 0 := by
    dsimp only [P1]; unfold psi547
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (27 : ℤ) 507, mul_comm (13 : ℤ) 507,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (27 : ℤ) • psi547d φ P + (13 : ℤ) • φ (psi547d φ P) = psi547 φ (psi547d φ P) := rfl
    rw [this, hnorm2 P, h547P, zsmul_zero]
  have hk2 : psi547d φ P2 = 0 := by
    dsimp only [P2]; unfold psi547d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (14 : ℤ) 507, mul_comm (13 : ℤ) 507,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (14 : ℤ) • psi547 φ P - (13 : ℤ) • φ (psi547 φ P) = psi547d φ (psi547 φ P) := rfl
    rw [this, hnorm1 P, h547P, zsmul_zero]
  have ha1 : (13 : ℤ) • φ P1 = (-27 : ℤ) • P1 := by
    unfold psi547 at hk1
    calc (13 : ℤ) • φ P1 = ((27 : ℤ) • P1 + (13 : ℤ) • φ P1) - (27 : ℤ) • P1 := by abel
      _ = 0 - (27 : ℤ) • P1 := by rw [hk1]
      _ = (-27 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (13 : ℤ) • φ P2 = (14 : ℤ) • P2 := by
    unfold psi547d at hk2
    calc (13 : ℤ) • φ P2 = (14 : ℤ) • P2 - ((14 : ℤ) • P2 - (13 : ℤ) • φ P2) := by abel
      _ = (14 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (14 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B81F_2
