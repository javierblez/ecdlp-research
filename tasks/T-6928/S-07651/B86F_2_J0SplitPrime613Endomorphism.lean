import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B86F_2

def psi613 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (28 : ℤ) • P + (9 : ℤ) • φ P

def psi613d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P - (9 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 613` (`613 = 28^2 - 28*9 + 9^2`, trace `47`, Bezout `300*47 - 23*613 = 1`)
    CM Endomorphism `[28 + 9ω]`, Dual `[19 - 9ω]`, Cayley-Hamilton & Canonical `E[613]` Splitting Theorem. -/
theorem j0_split_prime_613_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi613 φ P + psi613d φ P = (47 : ℤ) • P) ∧
    (∀ P : G, psi613d φ (psi613 φ P) = (613 : ℤ) • P ∧ psi613 φ (psi613d φ P) = (613 : ℤ) • P) ∧
    (∀ P : G, psi613 φ (psi613 φ P) - (47 : ℤ) • psi613 φ P + (613 : ℤ) • P = 0) ∧
    (∀ P : G, psi613 φ P = 0 → (613 : ℤ) • P = 0) ∧
    (∀ P : G, psi613d φ P = 0 → (613 : ℤ) • P = 0) ∧
    (∀ P : G, psi613 φ P = 0 → psi613d φ P = 0 → P = 0) ∧
    (∀ P : G, (613 : ℤ) • P = 0 →
      let P1 := (300 : ℤ) • psi613d φ P
      let P2 := (300 : ℤ) • psi613 φ P
      P = P1 + P2 ∧ psi613 φ P1 = 0 ∧ psi613d φ P2 = 0 ∧
      (9 : ℤ) • φ P1 = (-28 : ℤ) • P1 ∧ (9 : ℤ) • φ P2 = (19 : ℤ) • P2) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi613 φ P + psi613d φ P = (47 : ℤ) • P := fun P => by
    unfold psi613 psi613d
    have htr_eq : (47 : ℤ) • P = (28 : ℤ) • P + (19 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi613d φ (psi613 φ P) = (613 : ℤ) • P := fun P => by
    unfold psi613d psi613
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (613 : ℤ) • P = (532 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (252 : ℤ) • φ P = (171 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi613 φ (psi613d φ P) = (613 : ℤ) • P := fun P => by
    unfold psi613 psi613d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (613 : ℤ) • P = (532 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (252 : ℤ) • φ P = (171 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi613 φ (psi613 φ P) - (47 : ℤ) • psi613 φ P + (613 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi613 φ P)
    rw [hnorm1 P] at h1
    calc psi613 φ (psi613 φ P) - (47 : ℤ) • psi613 φ P + (613 : ℤ) • P
        = (psi613 φ (psi613 φ P) + (613 : ℤ) • P) - (47 : ℤ) • psi613 φ P := by abel
      _ = (47 : ℤ) • psi613 φ P - (47 : ℤ) • psi613 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi613 φ P = 0 → (613 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi613d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi613d φ P = 0 → (613 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi613; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi613 φ P = 0 → psi613d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h613P : (613 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (47 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 300 * 47 - 23 * 613 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (300 * 47 - 23 * 613 : ℤ) • P := by congr 1
      _ = (300 : ℤ) • ((47 : ℤ) • P) - (23 : ℤ) • ((613 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h613P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h613P
  set P1 := (300 : ℤ) • psi613d φ P
  set P2 := (300 : ℤ) • psi613 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (300 * 47 : ℤ) = 1 + 23 * 613 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h613P, zsmul_zero, add_zero]
  have hk1 : psi613 φ P1 = 0 := by
    dsimp only [P1]; unfold psi613
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (28 : ℤ) 300, mul_comm (9 : ℤ) 300,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (28 : ℤ) • psi613d φ P + (9 : ℤ) • φ (psi613d φ P) = psi613 φ (psi613d φ P) := rfl
    rw [this, hnorm2 P, h613P, zsmul_zero]
  have hk2 : psi613d φ P2 = 0 := by
    dsimp only [P2]; unfold psi613d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 300, mul_comm (9 : ℤ) 300,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (19 : ℤ) • psi613 φ P - (9 : ℤ) • φ (psi613 φ P) = psi613d φ (psi613 φ P) := rfl
    rw [this, hnorm1 P, h613P, zsmul_zero]
  have ha1 : (9 : ℤ) • φ P1 = (-28 : ℤ) • P1 := by
    unfold psi613 at hk1
    calc (9 : ℤ) • φ P1 = ((28 : ℤ) • P1 + (9 : ℤ) • φ P1) - (28 : ℤ) • P1 := by abel
      _ = 0 - (28 : ℤ) • P1 := by rw [hk1]
      _ = (-28 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (9 : ℤ) • φ P2 = (19 : ℤ) • P2 := by
    unfold psi613d at hk2
    calc (9 : ℤ) • φ P2 = (19 : ℤ) • P2 - ((19 : ℤ) • P2 - (9 : ℤ) • φ P2) := by abel
      _ = (19 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (19 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B86F_2
