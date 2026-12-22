import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B87F_2

def psi619 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (27 : ℤ) • P + (5 : ℤ) • φ P

def psi619d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 619` (`619 = 27^2 - 27*5 + 5^2`, trace `49`, Bezout `379*49 - 30*619 = 1`)
    CM Endomorphism `[27 + 5ω]`, Dual `[22 - 5ω]`, Cayley-Hamilton & Canonical `E[619]` Splitting Theorem. -/
theorem j0_split_prime_619_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi619 φ P + psi619d φ P = (49 : ℤ) • P) ∧
    (∀ P : G, psi619d φ (psi619 φ P) = (619 : ℤ) • P ∧ psi619 φ (psi619d φ P) = (619 : ℤ) • P) ∧
    (∀ P : G, psi619 φ (psi619 φ P) - (49 : ℤ) • psi619 φ P + (619 : ℤ) • P = 0) ∧
    (∀ P : G, psi619 φ P = 0 → (619 : ℤ) • P = 0) ∧
    (∀ P : G, psi619d φ P = 0 → (619 : ℤ) • P = 0) ∧
    (∀ P : G, psi619 φ P = 0 → psi619d φ P = 0 → P = 0) ∧
    (∀ P : G, (619 : ℤ) • P = 0 →
      let P1 := (379 : ℤ) • psi619d φ P
      let P2 := (379 : ℤ) • psi619 φ P
      P = P1 + P2 ∧ psi619 φ P1 = 0 ∧ psi619d φ P2 = 0 ∧
      (5 : ℤ) • φ P1 = (-27 : ℤ) • P1 ∧ (5 : ℤ) • φ P2 = (22 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi619 φ P + psi619d φ P = (49 : ℤ) • P := fun P => by
    unfold psi619 psi619d
    have htr_eq : (49 : ℤ) • P = (27 : ℤ) • P + (22 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi619d φ (psi619 φ P) = (619 : ℤ) • P := fun P => by
    unfold psi619d psi619
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (619 : ℤ) • P = (594 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (135 : ℤ) • φ P = (110 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi619 φ (psi619d φ P) = (619 : ℤ) • P := fun P => by
    unfold psi619 psi619d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (619 : ℤ) • P = (594 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (135 : ℤ) • φ P = (110 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi619 φ (psi619 φ P) - (49 : ℤ) • psi619 φ P + (619 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi619 φ P)
    rw [hnorm1 P] at h1
    calc psi619 φ (psi619 φ P) - (49 : ℤ) • psi619 φ P + (619 : ℤ) • P
        = (psi619 φ (psi619 φ P) + (619 : ℤ) • P) - (49 : ℤ) • psi619 φ P := by abel
      _ = (49 : ℤ) • psi619 φ P - (49 : ℤ) • psi619 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi619 φ P = 0 → (619 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi619d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi619d φ P = 0 → (619 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi619; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi619 φ P = 0 → psi619d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h619P : (619 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (49 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 379 * 49 - 30 * 619 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (379 * 49 - 30 * 619 : ℤ) • P := by congr 1
      _ = (379 : ℤ) • ((49 : ℤ) • P) - (30 : ℤ) • ((619 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h619P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h619P
  set P1 := (379 : ℤ) • psi619d φ P
  set P2 := (379 : ℤ) • psi619 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (379 * 49 : ℤ) = 1 + 30 * 619 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h619P, zsmul_zero, add_zero]
  have hk1 : psi619 φ P1 = 0 := by
    dsimp only [P1]; unfold psi619
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (27 : ℤ) 379, mul_comm (5 : ℤ) 379,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (27 : ℤ) • psi619d φ P + (5 : ℤ) • φ (psi619d φ P) = psi619 φ (psi619d φ P) := rfl
    rw [this, hnorm2 P, h619P, zsmul_zero]
  have hk2 : psi619d φ P2 = 0 := by
    dsimp only [P2]; unfold psi619d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 379, mul_comm (5 : ℤ) 379,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (22 : ℤ) • psi619 φ P - (5 : ℤ) • φ (psi619 φ P) = psi619d φ (psi619 φ P) := rfl
    rw [this, hnorm1 P, h619P, zsmul_zero]
  have ha1 : (5 : ℤ) • φ P1 = (-27 : ℤ) • P1 := by
    unfold psi619 at hk1
    calc (5 : ℤ) • φ P1 = ((27 : ℤ) • P1 + (5 : ℤ) • φ P1) - (27 : ℤ) • P1 := by abel
      _ = 0 - (27 : ℤ) • P1 := by rw [hk1]
      _ = (-27 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (5 : ℤ) • φ P2 = (22 : ℤ) • P2 := by
    unfold psi619d at hk2
    calc (5 : ℤ) • φ P2 = (22 : ℤ) • P2 - ((22 : ℤ) • P2 - (5 : ℤ) • φ P2) := by abel
      _ = (22 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (22 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B87F_2
