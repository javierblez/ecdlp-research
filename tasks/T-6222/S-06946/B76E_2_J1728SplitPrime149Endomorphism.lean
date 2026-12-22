import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B76E_2

def psi149 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P + (7 : ℤ) • φ P

def psi149d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 149` (`149 = 10^2 + 7^2`, trace `20`, Bezout `82*20 - 11*149 = 1`)
    CM Endomorphism `[10 + 7i]`, Dual `[10 - 7i]`, Cayley-Hamilton & Canonical `E[149]` Splitting Theorem. -/
theorem j1728_split_prime_149_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi149 φ P + psi149d φ P = (20 : ℤ) • P) ∧
    (∀ P : G, psi149d φ (psi149 φ P) = (149 : ℤ) • P ∧ psi149 φ (psi149d φ P) = (149 : ℤ) • P) ∧
    (∀ P : G, psi149 φ (psi149 φ P) - (20 : ℤ) • psi149 φ P + (149 : ℤ) • P = 0) ∧
    (∀ P : G, psi149 φ P = 0 → (149 : ℤ) • P = 0) ∧
    (∀ P : G, psi149d φ P = 0 → (149 : ℤ) • P = 0) ∧
    (∀ P : G, psi149 φ P = 0 → psi149d φ P = 0 → P = 0) ∧
    (∀ P : G, (149 : ℤ) • P = 0 →
      let P1 := (82 : ℤ) • psi149d φ P
      let P2 := (82 : ℤ) • psi149 φ P
      P = P1 + P2 ∧ psi149 φ P1 = 0 ∧ psi149d φ P2 = 0 ∧
      (7 : ℤ) • φ P1 = (-10 : ℤ) • P1 ∧ (7 : ℤ) • φ P2 = (10 : ℤ) • P2) := by
  have htr : ∀ P : G, psi149 φ P + psi149d φ P = (20 : ℤ) • P := fun P => by
    unfold psi149 psi149d
    have htr_eq : (20 : ℤ) • P = (10 : ℤ) • P + (10 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi149d φ (psi149 φ P) = (149 : ℤ) • P := fun P => by
    unfold psi149d psi149
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (149 : ℤ) • P = (100 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi149 φ (psi149d φ P) = (149 : ℤ) • P := fun P => by
    unfold psi149 psi149d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (149 : ℤ) • P = (100 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi149 φ (psi149 φ P) - (20 : ℤ) • psi149 φ P + (149 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi149 φ P)
    rw [hnorm1 P] at h1
    calc psi149 φ (psi149 φ P) - (20 : ℤ) • psi149 φ P + (149 : ℤ) • P
        = (psi149 φ (psi149 φ P) + (149 : ℤ) • P) - (20 : ℤ) • psi149 φ P := by abel
      _ = (20 : ℤ) • psi149 φ P - (20 : ℤ) • psi149 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi149 φ P = 0 → (149 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi149d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi149d φ P = 0 → (149 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi149; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi149 φ P = 0 → psi149d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h149P : (149 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (20 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 82 * 20 - 11 * 149 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (82 * 20 - 11 * 149 : ℤ) • P := by rw [hbez]
      _ = (82 : ℤ) • ((20 : ℤ) • P) - (11 : ℤ) • ((149 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h149P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h149P
  set P1 := (82 : ℤ) • psi149d φ P
  set P2 := (82 : ℤ) • psi149 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (82 * 20 : ℤ) = 1 + 11 * 149 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h149P, zsmul_zero, add_zero]
  have hk1 : psi149 φ P1 = 0 := by
    dsimp only [P1]; unfold psi149
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 82, mul_comm (7 : ℤ) 82,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (10 : ℤ) • psi149d φ P + (7 : ℤ) • φ (psi149d φ P) = psi149 φ (psi149d φ P) := rfl
    rw [this, hnorm2 P, h149P, zsmul_zero]
  have hk2 : psi149d φ P2 = 0 := by
    dsimp only [P2]; unfold psi149d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 82, mul_comm (7 : ℤ) 82,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (10 : ℤ) • psi149 φ P - (7 : ℤ) • φ (psi149 φ P) = psi149d φ (psi149 φ P) := rfl
    rw [this, hnorm1 P, h149P, zsmul_zero]
  have ha1 : (7 : ℤ) • φ P1 = (-10 : ℤ) • P1 := by
    unfold psi149 at hk1
    calc (7 : ℤ) • φ P1 = ((10 : ℤ) • P1 + (7 : ℤ) • φ P1) - (10 : ℤ) • P1 := by abel
      _ = 0 - (10 : ℤ) • P1 := by rw [hk1]
      _ = (-10 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (7 : ℤ) • φ P2 = (10 : ℤ) • P2 := by
    unfold psi149d at hk2
    calc (7 : ℤ) • φ P2 = (10 : ℤ) • P2 - ((10 : ℤ) • P2 - (7 : ℤ) • φ P2) := by abel
      _ = (10 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (10 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B76E_2
