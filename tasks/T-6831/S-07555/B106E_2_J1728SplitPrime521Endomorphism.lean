import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B106E_2

def psi521 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P + (11 : ℤ) • φ P

def psi521d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P - (11 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 521` (`521 = 20^2 + 11^2`, trace `40`, Bezout `508*40 - 39*521 = 1`)
    CM Endomorphism `[20 + 11i]`, Dual `[20 - 11i]`, Cayley-Hamilton & Canonical `E[521]` Splitting Theorem. -/
theorem j1728_split_prime_521_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi521 φ P + psi521d φ P = (40 : ℤ) • P) ∧
    (∀ P : G, psi521d φ (psi521 φ P) = (521 : ℤ) • P ∧ psi521 φ (psi521d φ P) = (521 : ℤ) • P) ∧
    (∀ P : G, psi521 φ (psi521 φ P) - (40 : ℤ) • psi521 φ P + (521 : ℤ) • P = 0) ∧
    (∀ P : G, psi521 φ P = 0 → (521 : ℤ) • P = 0) ∧
    (∀ P : G, psi521d φ P = 0 → (521 : ℤ) • P = 0) ∧
    (∀ P : G, psi521 φ P = 0 → psi521d φ P = 0 → P = 0) ∧
    (∀ P : G, (521 : ℤ) • P = 0 →
      let P1 := (508 : ℤ) • psi521d φ P
      let P2 := (508 : ℤ) • psi521 φ P
      P = P1 + P2 ∧ psi521 φ P1 = 0 ∧ psi521d φ P2 = 0 ∧
      (11 : ℤ) • φ P1 = (-20 : ℤ) • P1 ∧ (11 : ℤ) • φ P2 = (20 : ℤ) • P2) := by
  have htr : ∀ P : G, psi521 φ P + psi521d φ P = (40 : ℤ) • P := fun P => by
    unfold psi521 psi521d
    have htr_eq : (40 : ℤ) • P = (20 : ℤ) • P + (20 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi521d φ (psi521 φ P) = (521 : ℤ) • P := fun P => by
    unfold psi521d psi521
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (521 : ℤ) • P = (400 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi521 φ (psi521d φ P) = (521 : ℤ) • P := fun P => by
    unfold psi521 psi521d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (521 : ℤ) • P = (400 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi521 φ (psi521 φ P) - (40 : ℤ) • psi521 φ P + (521 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi521 φ P)
    rw [hnorm1 P] at h1
    calc psi521 φ (psi521 φ P) - (40 : ℤ) • psi521 φ P + (521 : ℤ) • P
        = (psi521 φ (psi521 φ P) + (521 : ℤ) • P) - (40 : ℤ) • psi521 φ P := by abel
      _ = (40 : ℤ) • psi521 φ P - (40 : ℤ) • psi521 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi521 φ P = 0 → (521 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi521d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi521d φ P = 0 → (521 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi521; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi521 φ P = 0 → psi521d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h521P : (521 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (40 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 508 * 40 - 39 * 521 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (508 * 40 - 39 * 521 : ℤ) • P := by congr 1
      _ = (508 : ℤ) • ((40 : ℤ) • P) - (39 : ℤ) • ((521 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h521P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h521P
  set P1 := (508 : ℤ) • psi521d φ P
  set P2 := (508 : ℤ) • psi521 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (508 * 40 : ℤ) = 1 + 39 * 521 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h521P, zsmul_zero, add_zero]
  have hk1 : psi521 φ P1 = 0 := by
    dsimp only [P1]; unfold psi521
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 508, mul_comm (11 : ℤ) 508,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (20 : ℤ) • psi521d φ P + (11 : ℤ) • φ (psi521d φ P) = psi521 φ (psi521d φ P) := rfl
    rw [this, hnorm2 P, h521P, zsmul_zero]
  have hk2 : psi521d φ P2 = 0 := by
    dsimp only [P2]; unfold psi521d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 508, mul_comm (11 : ℤ) 508,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (20 : ℤ) • psi521 φ P - (11 : ℤ) • φ (psi521 φ P) = psi521d φ (psi521 φ P) := rfl
    rw [this, hnorm1 P, h521P, zsmul_zero]
  have ha1 : (11 : ℤ) • φ P1 = (-20 : ℤ) • P1 := by
    unfold psi521 at hk1
    calc (11 : ℤ) • φ P1 = ((20 : ℤ) • P1 + (11 : ℤ) • φ P1) - (20 : ℤ) • P1 := by abel
      _ = 0 - (20 : ℤ) • P1 := by rw [hk1]
      _ = (-20 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (11 : ℤ) • φ P2 = (20 : ℤ) • P2 := by
    unfold psi521d at hk2
    calc (11 : ℤ) • φ P2 = (20 : ℤ) • P2 - ((20 : ℤ) • P2 - (11 : ℤ) • φ P2) := by abel
      _ = (20 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (20 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B106E_2
