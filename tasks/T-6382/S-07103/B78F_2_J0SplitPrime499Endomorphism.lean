import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B78F_2

def psi499 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (25 : ℤ) • P + (7 : ℤ) • φ P

def psi499d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (18 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 499` (`499 = 25^2 - 25*7 + 7^2`, trace `43`, Bezout `441*43 - 38*499 = 1`)
    CM Endomorphism `[25 + 7ω]`, Dual `[18 - 7ω]`, Cayley-Hamilton & Canonical `E[499]` Splitting Theorem. -/
theorem j0_split_prime_499_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi499 φ P + psi499d φ P = (43 : ℤ) • P) ∧
    (∀ P : G, psi499d φ (psi499 φ P) = (499 : ℤ) • P ∧ psi499 φ (psi499d φ P) = (499 : ℤ) • P) ∧
    (∀ P : G, psi499 φ (psi499 φ P) - (43 : ℤ) • psi499 φ P + (499 : ℤ) • P = 0) ∧
    (∀ P : G, psi499 φ P = 0 → (499 : ℤ) • P = 0) ∧
    (∀ P : G, psi499d φ P = 0 → (499 : ℤ) • P = 0) ∧
    (∀ P : G, psi499 φ P = 0 → psi499d φ P = 0 → P = 0) ∧
    (∀ P : G, (499 : ℤ) • P = 0 →
      let P1 := (441 : ℤ) • psi499d φ P
      let P2 := (441 : ℤ) • psi499 φ P
      P = P1 + P2 ∧ psi499 φ P1 = 0 ∧ psi499d φ P2 = 0 ∧
      (7 : ℤ) • φ P1 = (-25 : ℤ) • P1 ∧ (7 : ℤ) • φ P2 = (18 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi499 φ P + psi499d φ P = (43 : ℤ) • P := fun P => by
    unfold psi499 psi499d
    have htr_eq : (43 : ℤ) • P = (25 : ℤ) • P + (18 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi499d φ (psi499 φ P) = (499 : ℤ) • P := fun P => by
    unfold psi499d psi499
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (499 : ℤ) • P = (450 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (175 : ℤ) • φ P = (126 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi499 φ (psi499d φ P) = (499 : ℤ) • P := fun P => by
    unfold psi499 psi499d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (499 : ℤ) • P = (450 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (175 : ℤ) • φ P = (126 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi499 φ (psi499 φ P) - (43 : ℤ) • psi499 φ P + (499 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi499 φ P)
    rw [hnorm1 P] at h1
    calc psi499 φ (psi499 φ P) - (43 : ℤ) • psi499 φ P + (499 : ℤ) • P
        = (psi499 φ (psi499 φ P) + (499 : ℤ) • P) - (43 : ℤ) • psi499 φ P := by abel
      _ = (43 : ℤ) • psi499 φ P - (43 : ℤ) • psi499 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi499 φ P = 0 → (499 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi499d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi499d φ P = 0 → (499 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi499; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi499 φ P = 0 → psi499d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h499P : (499 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (43 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 441 * 43 - 38 * 499 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (441 * 43 - 38 * 499 : ℤ) • P := by rw [hbez]
      _ = (441 : ℤ) • ((43 : ℤ) • P) - (38 : ℤ) • ((499 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h499P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h499P
  set P1 := (441 : ℤ) • psi499d φ P
  set P2 := (441 : ℤ) • psi499 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (441 * 43 : ℤ) = 1 + 38 * 499 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h499P, zsmul_zero, add_zero]
  have hk1 : psi499 φ P1 = 0 := by
    dsimp only [P1]; unfold psi499
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (25 : ℤ) 441, mul_comm (7 : ℤ) 441,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (25 : ℤ) • psi499d φ P + (7 : ℤ) • φ (psi499d φ P) = psi499 φ (psi499d φ P) := rfl
    rw [this, hnorm2 P, h499P, zsmul_zero]
  have hk2 : psi499d φ P2 = 0 := by
    dsimp only [P2]; unfold psi499d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (18 : ℤ) 441, mul_comm (7 : ℤ) 441,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (18 : ℤ) • psi499 φ P - (7 : ℤ) • φ (psi499 φ P) = psi499d φ (psi499 φ P) := rfl
    rw [this, hnorm1 P, h499P, zsmul_zero]
  have ha1 : (7 : ℤ) • φ P1 = (-25 : ℤ) • P1 := by
    unfold psi499 at hk1
    calc (7 : ℤ) • φ P1 = ((25 : ℤ) • P1 + (7 : ℤ) • φ P1) - (25 : ℤ) • P1 := by abel
      _ = 0 - (25 : ℤ) • P1 := by rw [hk1]
      _ = (-25 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (7 : ℤ) • φ P2 = (18 : ℤ) • P2 := by
    unfold psi499d at hk2
    calc (7 : ℤ) • φ P2 = (18 : ℤ) • P2 - ((18 : ℤ) • P2 - (7 : ℤ) • φ P2) := by abel
      _ = (18 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (18 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B78F_2
