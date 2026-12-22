import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B109E_2

def psi569 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P + (13 : ℤ) • φ P

def psi569d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P - (13 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 569` (`569 = 20^2 + 13^2`, trace `40`, Bezout `441*40 - 31*569 = 1`)
    CM Endomorphism `[20 + 13i]`, Dual `[20 - 13i]`, Cayley-Hamilton & Canonical `E[569]` Splitting Theorem. -/
theorem j1728_split_prime_569_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi569 φ P + psi569d φ P = (40 : ℤ) • P) ∧
    (∀ P : G, psi569d φ (psi569 φ P) = (569 : ℤ) • P ∧ psi569 φ (psi569d φ P) = (569 : ℤ) • P) ∧
    (∀ P : G, psi569 φ (psi569 φ P) - (40 : ℤ) • psi569 φ P + (569 : ℤ) • P = 0) ∧
    (∀ P : G, psi569 φ P = 0 → (569 : ℤ) • P = 0) ∧
    (∀ P : G, psi569d φ P = 0 → (569 : ℤ) • P = 0) ∧
    (∀ P : G, psi569 φ P = 0 → psi569d φ P = 0 → P = 0) ∧
    (∀ P : G, (569 : ℤ) • P = 0 →
      let P1 := (441 : ℤ) • psi569d φ P
      let P2 := (441 : ℤ) • psi569 φ P
      P = P1 + P2 ∧ psi569 φ P1 = 0 ∧ psi569d φ P2 = 0 ∧
      (13 : ℤ) • φ P1 = (-20 : ℤ) • P1 ∧ (13 : ℤ) • φ P2 = (20 : ℤ) • P2) := by
  have htr : ∀ P : G, psi569 φ P + psi569d φ P = (40 : ℤ) • P := fun P => by
    unfold psi569 psi569d
    have htr_eq : (40 : ℤ) • P = (20 : ℤ) • P + (20 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi569d φ (psi569 φ P) = (569 : ℤ) • P := fun P => by
    unfold psi569d psi569
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (569 : ℤ) • P = (400 : ℤ) • P + (169 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi569 φ (psi569d φ P) = (569 : ℤ) • P := fun P => by
    unfold psi569 psi569d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (569 : ℤ) • P = (400 : ℤ) • P + (169 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi569 φ (psi569 φ P) - (40 : ℤ) • psi569 φ P + (569 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi569 φ P)
    rw [hnorm1 P] at h1
    calc psi569 φ (psi569 φ P) - (40 : ℤ) • psi569 φ P + (569 : ℤ) • P
        = (psi569 φ (psi569 φ P) + (569 : ℤ) • P) - (40 : ℤ) • psi569 φ P := by abel
      _ = (40 : ℤ) • psi569 φ P - (40 : ℤ) • psi569 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi569 φ P = 0 → (569 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi569d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi569d φ P = 0 → (569 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi569; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi569 φ P = 0 → psi569d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h569P : (569 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (40 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 441 * 40 - 31 * 569 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (441 * 40 - 31 * 569 : ℤ) • P := by congr 1
      _ = (441 : ℤ) • ((40 : ℤ) • P) - (31 : ℤ) • ((569 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h569P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h569P
  set P1 := (441 : ℤ) • psi569d φ P
  set P2 := (441 : ℤ) • psi569 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (441 * 40 : ℤ) = 1 + 31 * 569 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h569P, zsmul_zero, add_zero]
  have hk1 : psi569 φ P1 = 0 := by
    dsimp only [P1]; unfold psi569
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 441, mul_comm (13 : ℤ) 441,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (20 : ℤ) • psi569d φ P + (13 : ℤ) • φ (psi569d φ P) = psi569 φ (psi569d φ P) := rfl
    rw [this, hnorm2 P, h569P, zsmul_zero]
  have hk2 : psi569d φ P2 = 0 := by
    dsimp only [P2]; unfold psi569d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 441, mul_comm (13 : ℤ) 441,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (20 : ℤ) • psi569 φ P - (13 : ℤ) • φ (psi569 φ P) = psi569d φ (psi569 φ P) := rfl
    rw [this, hnorm1 P, h569P, zsmul_zero]
  have ha1 : (13 : ℤ) • φ P1 = (-20 : ℤ) • P1 := by
    unfold psi569 at hk1
    calc (13 : ℤ) • φ P1 = ((20 : ℤ) • P1 + (13 : ℤ) • φ P1) - (20 : ℤ) • P1 := by abel
      _ = 0 - (20 : ℤ) • P1 := by rw [hk1]
      _ = (-20 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (13 : ℤ) • φ P2 = (20 : ℤ) • P2 := by
    unfold psi569d at hk2
    calc (13 : ℤ) • φ P2 = (20 : ℤ) • P2 - ((20 : ℤ) • P2 - (13 : ℤ) • φ P2) := by abel
      _ = (20 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (20 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B109E_2
