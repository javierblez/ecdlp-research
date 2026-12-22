import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B119E_2

def psi677 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P + (1 : ℤ) • φ P

def psi677d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P - (1 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 677` (`677 = 26^2 + 1^2`, trace `52`, Bezout `664*52 - 51*677 = 1`)
    CM Endomorphism `[26 + 1i]`, Dual `[26 - 1i]`, Cayley-Hamilton & Canonical `E[677]` Splitting Theorem. -/
theorem j1728_split_prime_677_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi677 φ P + psi677d φ P = (52 : ℤ) • P) ∧
    (∀ P : G, psi677d φ (psi677 φ P) = (677 : ℤ) • P ∧ psi677 φ (psi677d φ P) = (677 : ℤ) • P) ∧
    (∀ P : G, psi677 φ (psi677 φ P) - (52 : ℤ) • psi677 φ P + (677 : ℤ) • P = 0) ∧
    (∀ P : G, psi677 φ P = 0 → (677 : ℤ) • P = 0) ∧
    (∀ P : G, psi677d φ P = 0 → (677 : ℤ) • P = 0) ∧
    (∀ P : G, psi677 φ P = 0 → psi677d φ P = 0 → P = 0) ∧
    (∀ P : G, (677 : ℤ) • P = 0 →
      let P1 := (664 : ℤ) • psi677d φ P
      let P2 := (664 : ℤ) • psi677 φ P
      P = P1 + P2 ∧ psi677 φ P1 = 0 ∧ psi677d φ P2 = 0 ∧
      (1 : ℤ) • φ P1 = (-26 : ℤ) • P1 ∧ (1 : ℤ) • φ P2 = (26 : ℤ) • P2) := by
  have htr : ∀ P : G, psi677 φ P + psi677d φ P = (52 : ℤ) • P := fun P => by
    unfold psi677 psi677d
    have htr_eq : (52 : ℤ) • P = (26 : ℤ) • P + (26 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi677d φ (psi677 φ P) = (677 : ℤ) • P := fun P => by
    unfold psi677d psi677
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (677 : ℤ) • P = (676 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi677 φ (psi677d φ P) = (677 : ℤ) • P := fun P => by
    unfold psi677 psi677d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (677 : ℤ) • P = (676 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi677 φ (psi677 φ P) - (52 : ℤ) • psi677 φ P + (677 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi677 φ P)
    rw [hnorm1 P] at h1
    calc psi677 φ (psi677 φ P) - (52 : ℤ) • psi677 φ P + (677 : ℤ) • P
        = (psi677 φ (psi677 φ P) + (677 : ℤ) • P) - (52 : ℤ) • psi677 φ P := by abel
      _ = (52 : ℤ) • psi677 φ P - (52 : ℤ) • psi677 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi677 φ P = 0 → (677 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi677d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi677d φ P = 0 → (677 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi677; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi677 φ P = 0 → psi677d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h677P : (677 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (52 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 664 * 52 - 51 * 677 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (664 * 52 - 51 * 677 : ℤ) • P := by congr 1
      _ = (664 : ℤ) • ((52 : ℤ) • P) - (51 : ℤ) • ((677 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h677P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h677P
  set P1 := (664 : ℤ) • psi677d φ P
  set P2 := (664 : ℤ) • psi677 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (664 * 52 : ℤ) = 1 + 51 * 677 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h677P, zsmul_zero, add_zero]
  have hk1 : psi677 φ P1 = 0 := by
    dsimp only [P1]; unfold psi677
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 664, mul_comm (1 : ℤ) 664,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (26 : ℤ) • psi677d φ P + (1 : ℤ) • φ (psi677d φ P) = psi677 φ (psi677d φ P) := rfl
    rw [this, hnorm2 P, h677P, zsmul_zero]
  have hk2 : psi677d φ P2 = 0 := by
    dsimp only [P2]; unfold psi677d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 664, mul_comm (1 : ℤ) 664,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (26 : ℤ) • psi677 φ P - (1 : ℤ) • φ (psi677 φ P) = psi677d φ (psi677 φ P) := rfl
    rw [this, hnorm1 P, h677P, zsmul_zero]
  have ha1 : (1 : ℤ) • φ P1 = (-26 : ℤ) • P1 := by
    unfold psi677 at hk1
    calc (1 : ℤ) • φ P1 = ((26 : ℤ) • P1 + (1 : ℤ) • φ P1) - (26 : ℤ) • P1 := by abel
      _ = 0 - (26 : ℤ) • P1 := by rw [hk1]
      _ = (-26 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (1 : ℤ) • φ P2 = (26 : ℤ) • P2 := by
    unfold psi677d at hk2
    calc (1 : ℤ) • φ P2 = (26 : ℤ) • P2 - ((26 : ℤ) • P2 - (1 : ℤ) • φ P2) := by abel
      _ = (26 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (26 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B119E_2
