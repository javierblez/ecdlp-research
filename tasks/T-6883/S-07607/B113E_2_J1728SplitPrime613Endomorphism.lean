import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B113E_2

def psi613 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (18 : ℤ) • P + (17 : ℤ) • φ P

def psi613d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (18 : ℤ) • P - (17 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 613` (`613 = 18^2 + 17^2`, trace `36`, Bezout `596*36 - 35*613 = 1`)
    CM Endomorphism `[18 + 17i]`, Dual `[18 - 17i]`, Cayley-Hamilton & Canonical `E[613]` Splitting Theorem. -/
theorem j1728_split_prime_613_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi613 φ P + psi613d φ P = (36 : ℤ) • P) ∧
    (∀ P : G, psi613d φ (psi613 φ P) = (613 : ℤ) • P ∧ psi613 φ (psi613d φ P) = (613 : ℤ) • P) ∧
    (∀ P : G, psi613 φ (psi613 φ P) - (36 : ℤ) • psi613 φ P + (613 : ℤ) • P = 0) ∧
    (∀ P : G, psi613 φ P = 0 → (613 : ℤ) • P = 0) ∧
    (∀ P : G, psi613d φ P = 0 → (613 : ℤ) • P = 0) ∧
    (∀ P : G, psi613 φ P = 0 → psi613d φ P = 0 → P = 0) ∧
    (∀ P : G, (613 : ℤ) • P = 0 →
      let P1 := (596 : ℤ) • psi613d φ P
      let P2 := (596 : ℤ) • psi613 φ P
      P = P1 + P2 ∧ psi613 φ P1 = 0 ∧ psi613d φ P2 = 0 ∧
      (17 : ℤ) • φ P1 = (-18 : ℤ) • P1 ∧ (17 : ℤ) • φ P2 = (18 : ℤ) • P2) := by
  have htr : ∀ P : G, psi613 φ P + psi613d φ P = (36 : ℤ) • P := fun P => by
    unfold psi613 psi613d
    have htr_eq : (36 : ℤ) • P = (18 : ℤ) • P + (18 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi613d φ (psi613 φ P) = (613 : ℤ) • P := fun P => by
    unfold psi613d psi613
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (613 : ℤ) • P = (324 : ℤ) • P + (289 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi613 φ (psi613d φ P) = (613 : ℤ) • P := fun P => by
    unfold psi613 psi613d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (613 : ℤ) • P = (324 : ℤ) • P + (289 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi613 φ (psi613 φ P) - (36 : ℤ) • psi613 φ P + (613 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi613 φ P)
    rw [hnorm1 P] at h1
    calc psi613 φ (psi613 φ P) - (36 : ℤ) • psi613 φ P + (613 : ℤ) • P
        = (psi613 φ (psi613 φ P) + (613 : ℤ) • P) - (36 : ℤ) • psi613 φ P := by abel
      _ = (36 : ℤ) • psi613 φ P - (36 : ℤ) • psi613 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi613 φ P = 0 → (613 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi613d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi613d φ P = 0 → (613 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi613; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi613 φ P = 0 → psi613d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h613P : (613 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (36 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 596 * 36 - 35 * 613 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (596 * 36 - 35 * 613 : ℤ) • P := by congr 1
      _ = (596 : ℤ) • ((36 : ℤ) • P) - (35 : ℤ) • ((613 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h613P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h613P
  set P1 := (596 : ℤ) • psi613d φ P
  set P2 := (596 : ℤ) • psi613 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (596 * 36 : ℤ) = 1 + 35 * 613 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h613P, zsmul_zero, add_zero]
  have hk1 : psi613 φ P1 = 0 := by
    dsimp only [P1]; unfold psi613
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (18 : ℤ) 596, mul_comm (17 : ℤ) 596,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (18 : ℤ) • psi613d φ P + (17 : ℤ) • φ (psi613d φ P) = psi613 φ (psi613d φ P) := rfl
    rw [this, hnorm2 P, h613P, zsmul_zero]
  have hk2 : psi613d φ P2 = 0 := by
    dsimp only [P2]; unfold psi613d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (18 : ℤ) 596, mul_comm (17 : ℤ) 596,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (18 : ℤ) • psi613 φ P - (17 : ℤ) • φ (psi613 φ P) = psi613d φ (psi613 φ P) := rfl
    rw [this, hnorm1 P, h613P, zsmul_zero]
  have ha1 : (17 : ℤ) • φ P1 = (-18 : ℤ) • P1 := by
    unfold psi613 at hk1
    calc (17 : ℤ) • φ P1 = ((18 : ℤ) • P1 + (17 : ℤ) • φ P1) - (18 : ℤ) • P1 := by abel
      _ = 0 - (18 : ℤ) • P1 := by rw [hk1]
      _ = (-18 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (17 : ℤ) • φ P2 = (18 : ℤ) • P2 := by
    unfold psi613d at hk2
    calc (17 : ℤ) • φ P2 = (18 : ℤ) • P2 - ((18 : ℤ) • P2 - (17 : ℤ) • φ P2) := by abel
      _ = (18 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (18 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B113E_2
