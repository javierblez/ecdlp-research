import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B79F_2

def psi523 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P + (9 : ℤ) • φ P

def psi523d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P - (9 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 523` (`523 = 26^2 - 26*9 + 9^2`, trace `43`, Bezout `73*43 - 6*523 = 1`)
    CM Endomorphism `[26 + 9ω]`, Dual `[17 - 9ω]`, Cayley-Hamilton & Canonical `E[523]` Splitting Theorem. -/
theorem j0_split_prime_523_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi523 φ P + psi523d φ P = (43 : ℤ) • P) ∧
    (∀ P : G, psi523d φ (psi523 φ P) = (523 : ℤ) • P ∧ psi523 φ (psi523d φ P) = (523 : ℤ) • P) ∧
    (∀ P : G, psi523 φ (psi523 φ P) - (43 : ℤ) • psi523 φ P + (523 : ℤ) • P = 0) ∧
    (∀ P : G, psi523 φ P = 0 → (523 : ℤ) • P = 0) ∧
    (∀ P : G, psi523d φ P = 0 → (523 : ℤ) • P = 0) ∧
    (∀ P : G, psi523 φ P = 0 → psi523d φ P = 0 → P = 0) ∧
    (∀ P : G, (523 : ℤ) • P = 0 →
      let P1 := (73 : ℤ) • psi523d φ P
      let P2 := (73 : ℤ) • psi523 φ P
      P = P1 + P2 ∧ psi523 φ P1 = 0 ∧ psi523d φ P2 = 0 ∧
      (9 : ℤ) • φ P1 = (-26 : ℤ) • P1 ∧ (9 : ℤ) • φ P2 = (17 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi523 φ P + psi523d φ P = (43 : ℤ) • P := fun P => by
    unfold psi523 psi523d
    have htr_eq : (43 : ℤ) • P = (26 : ℤ) • P + (17 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi523d φ (psi523 φ P) = (523 : ℤ) • P := fun P => by
    unfold psi523d psi523
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (523 : ℤ) • P = (442 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (234 : ℤ) • φ P = (153 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi523 φ (psi523d φ P) = (523 : ℤ) • P := fun P => by
    unfold psi523 psi523d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (523 : ℤ) • P = (442 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (234 : ℤ) • φ P = (153 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi523 φ (psi523 φ P) - (43 : ℤ) • psi523 φ P + (523 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi523 φ P)
    rw [hnorm1 P] at h1
    calc psi523 φ (psi523 φ P) - (43 : ℤ) • psi523 φ P + (523 : ℤ) • P
        = (psi523 φ (psi523 φ P) + (523 : ℤ) • P) - (43 : ℤ) • psi523 φ P := by abel
      _ = (43 : ℤ) • psi523 φ P - (43 : ℤ) • psi523 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi523 φ P = 0 → (523 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi523d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi523d φ P = 0 → (523 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi523; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi523 φ P = 0 → psi523d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h523P : (523 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (43 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 73 * 43 - 6 * 523 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (73 * 43 - 6 * 523 : ℤ) • P := by rw [hbez]
      _ = (73 : ℤ) • ((43 : ℤ) • P) - (6 : ℤ) • ((523 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h523P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h523P
  set P1 := (73 : ℤ) • psi523d φ P
  set P2 := (73 : ℤ) • psi523 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (73 * 43 : ℤ) = 1 + 6 * 523 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h523P, zsmul_zero, add_zero]
  have hk1 : psi523 φ P1 = 0 := by
    dsimp only [P1]; unfold psi523
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 73, mul_comm (9 : ℤ) 73,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (26 : ℤ) • psi523d φ P + (9 : ℤ) • φ (psi523d φ P) = psi523 φ (psi523d φ P) := rfl
    rw [this, hnorm2 P, h523P, zsmul_zero]
  have hk2 : psi523d φ P2 = 0 := by
    dsimp only [P2]; unfold psi523d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (17 : ℤ) 73, mul_comm (9 : ℤ) 73,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (17 : ℤ) • psi523 φ P - (9 : ℤ) • φ (psi523 φ P) = psi523d φ (psi523 φ P) := rfl
    rw [this, hnorm1 P, h523P, zsmul_zero]
  have ha1 : (9 : ℤ) • φ P1 = (-26 : ℤ) • P1 := by
    unfold psi523 at hk1
    calc (9 : ℤ) • φ P1 = ((26 : ℤ) • P1 + (9 : ℤ) • φ P1) - (26 : ℤ) • P1 := by abel
      _ = 0 - (26 : ℤ) • P1 := by rw [hk1]
      _ = (-26 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (9 : ℤ) • φ P2 = (17 : ℤ) • P2 := by
    unfold psi523d at hk2
    calc (9 : ℤ) • φ P2 = (17 : ℤ) • P2 - ((17 : ℤ) • P2 - (9 : ℤ) • φ P2) := by abel
      _ = (17 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (17 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B79F_2
