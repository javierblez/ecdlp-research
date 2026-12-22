import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B116E_2

def psi653 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P + (13 : ℤ) • φ P

def psi653d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P - (13 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 653` (`653 = 22^2 + 13^2`, trace `44`, Bezout `282*44 - 19*653 = 1`)
    CM Endomorphism `[22 + 13i]`, Dual `[22 - 13i]`, Cayley-Hamilton & Canonical `E[653]` Splitting Theorem. -/
theorem j1728_split_prime_653_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi653 φ P + psi653d φ P = (44 : ℤ) • P) ∧
    (∀ P : G, psi653d φ (psi653 φ P) = (653 : ℤ) • P ∧ psi653 φ (psi653d φ P) = (653 : ℤ) • P) ∧
    (∀ P : G, psi653 φ (psi653 φ P) - (44 : ℤ) • psi653 φ P + (653 : ℤ) • P = 0) ∧
    (∀ P : G, psi653 φ P = 0 → (653 : ℤ) • P = 0) ∧
    (∀ P : G, psi653d φ P = 0 → (653 : ℤ) • P = 0) ∧
    (∀ P : G, psi653 φ P = 0 → psi653d φ P = 0 → P = 0) ∧
    (∀ P : G, (653 : ℤ) • P = 0 →
      let P1 := (282 : ℤ) • psi653d φ P
      let P2 := (282 : ℤ) • psi653 φ P
      P = P1 + P2 ∧ psi653 φ P1 = 0 ∧ psi653d φ P2 = 0 ∧
      (13 : ℤ) • φ P1 = (-22 : ℤ) • P1 ∧ (13 : ℤ) • φ P2 = (22 : ℤ) • P2) := by
  have htr : ∀ P : G, psi653 φ P + psi653d φ P = (44 : ℤ) • P := fun P => by
    unfold psi653 psi653d
    have htr_eq : (44 : ℤ) • P = (22 : ℤ) • P + (22 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi653d φ (psi653 φ P) = (653 : ℤ) • P := fun P => by
    unfold psi653d psi653
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (653 : ℤ) • P = (484 : ℤ) • P + (169 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi653 φ (psi653d φ P) = (653 : ℤ) • P := fun P => by
    unfold psi653 psi653d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (653 : ℤ) • P = (484 : ℤ) • P + (169 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi653 φ (psi653 φ P) - (44 : ℤ) • psi653 φ P + (653 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi653 φ P)
    rw [hnorm1 P] at h1
    calc psi653 φ (psi653 φ P) - (44 : ℤ) • psi653 φ P + (653 : ℤ) • P
        = (psi653 φ (psi653 φ P) + (653 : ℤ) • P) - (44 : ℤ) • psi653 φ P := by abel
      _ = (44 : ℤ) • psi653 φ P - (44 : ℤ) • psi653 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi653 φ P = 0 → (653 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi653d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi653d φ P = 0 → (653 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi653; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi653 φ P = 0 → psi653d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h653P : (653 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (44 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 282 * 44 - 19 * 653 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (282 * 44 - 19 * 653 : ℤ) • P := by congr 1
      _ = (282 : ℤ) • ((44 : ℤ) • P) - (19 : ℤ) • ((653 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h653P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h653P
  set P1 := (282 : ℤ) • psi653d φ P
  set P2 := (282 : ℤ) • psi653 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (282 * 44 : ℤ) = 1 + 19 * 653 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h653P, zsmul_zero, add_zero]
  have hk1 : psi653 φ P1 = 0 := by
    dsimp only [P1]; unfold psi653
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 282, mul_comm (13 : ℤ) 282,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (22 : ℤ) • psi653d φ P + (13 : ℤ) • φ (psi653d φ P) = psi653 φ (psi653d φ P) := rfl
    rw [this, hnorm2 P, h653P, zsmul_zero]
  have hk2 : psi653d φ P2 = 0 := by
    dsimp only [P2]; unfold psi653d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 282, mul_comm (13 : ℤ) 282,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (22 : ℤ) • psi653 φ P - (13 : ℤ) • φ (psi653 φ P) = psi653d φ (psi653 φ P) := rfl
    rw [this, hnorm1 P, h653P, zsmul_zero]
  have ha1 : (13 : ℤ) • φ P1 = (-22 : ℤ) • P1 := by
    unfold psi653 at hk1
    calc (13 : ℤ) • φ P1 = ((22 : ℤ) • P1 + (13 : ℤ) • φ P1) - (22 : ℤ) • P1 := by abel
      _ = 0 - (22 : ℤ) • P1 := by rw [hk1]
      _ = (-22 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (13 : ℤ) • φ P2 = (22 : ℤ) • P2 := by
    unfold psi653d at hk2
    calc (13 : ℤ) • φ P2 = (22 : ℤ) • P2 - ((22 : ℤ) • P2 - (13 : ℤ) • φ P2) := by abel
      _ = (22 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (22 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B116E_2
