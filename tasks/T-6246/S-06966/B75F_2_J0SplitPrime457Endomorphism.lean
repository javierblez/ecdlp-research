import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B75F_2

def psi457 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (24 : ℤ) • P + (7 : ℤ) • φ P

def psi457d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 457` (`457 = 24^2 - 24*7 + 7^2`, trace `41`, Bezout `379*41 - 34*457 = 1`)
    CM Endomorphism `[24 + 7ω]`, Dual `[17 - 7ω]`, Cayley-Hamilton & Canonical `E[457]` Splitting Theorem. -/
theorem j0_split_prime_457_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi457 φ P + psi457d φ P = (41 : ℤ) • P) ∧
    (∀ P : G, psi457d φ (psi457 φ P) = (457 : ℤ) • P ∧ psi457 φ (psi457d φ P) = (457 : ℤ) • P) ∧
    (∀ P : G, psi457 φ (psi457 φ P) - (41 : ℤ) • psi457 φ P + (457 : ℤ) • P = 0) ∧
    (∀ P : G, psi457 φ P = 0 → (457 : ℤ) • P = 0) ∧
    (∀ P : G, psi457d φ P = 0 → (457 : ℤ) • P = 0) ∧
    (∀ P : G, psi457 φ P = 0 → psi457d φ P = 0 → P = 0) ∧
    (∀ P : G, (457 : ℤ) • P = 0 →
      let P1 := (379 : ℤ) • psi457d φ P
      let P2 := (379 : ℤ) • psi457 φ P
      P = P1 + P2 ∧ psi457 φ P1 = 0 ∧ psi457d φ P2 = 0 ∧
      (7 : ℤ) • φ P1 = (-24 : ℤ) • P1 ∧ (7 : ℤ) • φ P2 = (17 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi457 φ P + psi457d φ P = (41 : ℤ) • P := fun P => by
    unfold psi457 psi457d
    have htr_eq : (41 : ℤ) • P = (24 : ℤ) • P + (17 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi457d φ (psi457 φ P) = (457 : ℤ) • P := fun P => by
    unfold psi457d psi457
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (457 : ℤ) • P = (408 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (168 : ℤ) • φ P = (119 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi457 φ (psi457d φ P) = (457 : ℤ) • P := fun P => by
    unfold psi457 psi457d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (457 : ℤ) • P = (408 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (168 : ℤ) • φ P = (119 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi457 φ (psi457 φ P) - (41 : ℤ) • psi457 φ P + (457 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi457 φ P)
    rw [hnorm1 P] at h1
    calc psi457 φ (psi457 φ P) - (41 : ℤ) • psi457 φ P + (457 : ℤ) • P
        = (psi457 φ (psi457 φ P) + (457 : ℤ) • P) - (41 : ℤ) • psi457 φ P := by abel
      _ = (41 : ℤ) • psi457 φ P - (41 : ℤ) • psi457 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi457 φ P = 0 → (457 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi457d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi457d φ P = 0 → (457 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi457; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi457 φ P = 0 → psi457d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h457P : (457 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (41 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 379 * 41 - 34 * 457 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (379 * 41 - 34 * 457 : ℤ) • P := by rw [hbez]
      _ = (379 : ℤ) • ((41 : ℤ) • P) - (34 : ℤ) • ((457 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h457P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h457P
  set P1 := (379 : ℤ) • psi457d φ P
  set P2 := (379 : ℤ) • psi457 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (379 * 41 : ℤ) = 1 + 34 * 457 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h457P, zsmul_zero, add_zero]
  have hk1 : psi457 φ P1 = 0 := by
    dsimp only [P1]; unfold psi457
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (24 : ℤ) 379, mul_comm (7 : ℤ) 379,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (24 : ℤ) • psi457d φ P + (7 : ℤ) • φ (psi457d φ P) = psi457 φ (psi457d φ P) := rfl
    rw [this, hnorm2 P, h457P, zsmul_zero]
  have hk2 : psi457d φ P2 = 0 := by
    dsimp only [P2]; unfold psi457d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (17 : ℤ) 379, mul_comm (7 : ℤ) 379,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (17 : ℤ) • psi457 φ P - (7 : ℤ) • φ (psi457 φ P) = psi457d φ (psi457 φ P) := rfl
    rw [this, hnorm1 P, h457P, zsmul_zero]
  have ha1 : (7 : ℤ) • φ P1 = (-24 : ℤ) • P1 := by
    unfold psi457 at hk1
    calc (7 : ℤ) • φ P1 = ((24 : ℤ) • P1 + (7 : ℤ) • φ P1) - (24 : ℤ) • P1 := by abel
      _ = 0 - (24 : ℤ) • P1 := by rw [hk1]
      _ = (-24 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (7 : ℤ) • φ P2 = (17 : ℤ) • P2 := by
    unfold psi457d at hk2
    calc (7 : ℤ) • φ P2 = (17 : ℤ) • P2 - ((17 : ℤ) • P2 - (7 : ℤ) • φ P2) := by abel
      _ = (17 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (17 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B75F_2
