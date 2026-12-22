import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B97E_2

def psi397 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (6 : ℤ) • φ P

def psi397d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P - (6 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 397` (`397 = 19^2 + 6^2`, trace `38`, Bezout `303*38 - 29*397 = 1`)
    CM Endomorphism `[19 + 6i]`, Dual `[19 - 6i]`, Cayley-Hamilton & Canonical `E[397]` Splitting Theorem. -/
theorem j1728_split_prime_397_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi397 φ P + psi397d φ P = (38 : ℤ) • P) ∧
    (∀ P : G, psi397d φ (psi397 φ P) = (397 : ℤ) • P ∧ psi397 φ (psi397d φ P) = (397 : ℤ) • P) ∧
    (∀ P : G, psi397 φ (psi397 φ P) - (38 : ℤ) • psi397 φ P + (397 : ℤ) • P = 0) ∧
    (∀ P : G, psi397 φ P = 0 → (397 : ℤ) • P = 0) ∧
    (∀ P : G, psi397d φ P = 0 → (397 : ℤ) • P = 0) ∧
    (∀ P : G, psi397 φ P = 0 → psi397d φ P = 0 → P = 0) ∧
    (∀ P : G, (397 : ℤ) • P = 0 →
      let P1 := (303 : ℤ) • psi397d φ P
      let P2 := (303 : ℤ) • psi397 φ P
      P = P1 + P2 ∧ psi397 φ P1 = 0 ∧ psi397d φ P2 = 0 ∧
      (6 : ℤ) • φ P1 = (-19 : ℤ) • P1 ∧ (6 : ℤ) • φ P2 = (19 : ℤ) • P2) := by
  have htr : ∀ P : G, psi397 φ P + psi397d φ P = (38 : ℤ) • P := fun P => by
    unfold psi397 psi397d
    have htr_eq : (38 : ℤ) • P = (19 : ℤ) • P + (19 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi397d φ (psi397 φ P) = (397 : ℤ) • P := fun P => by
    unfold psi397d psi397
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (397 : ℤ) • P = (361 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi397 φ (psi397d φ P) = (397 : ℤ) • P := fun P => by
    unfold psi397 psi397d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (397 : ℤ) • P = (361 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi397 φ (psi397 φ P) - (38 : ℤ) • psi397 φ P + (397 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi397 φ P)
    rw [hnorm1 P] at h1
    calc psi397 φ (psi397 φ P) - (38 : ℤ) • psi397 φ P + (397 : ℤ) • P
        = (psi397 φ (psi397 φ P) + (397 : ℤ) • P) - (38 : ℤ) • psi397 φ P := by abel
      _ = (38 : ℤ) • psi397 φ P - (38 : ℤ) • psi397 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi397 φ P = 0 → (397 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi397d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi397d φ P = 0 → (397 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi397; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi397 φ P = 0 → psi397d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h397P : (397 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (38 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 303 * 38 - 29 * 397 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (303 * 38 - 29 * 397 : ℤ) • P := by congr 1
      _ = (303 : ℤ) • ((38 : ℤ) • P) - (29 : ℤ) • ((397 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h397P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h397P
  set P1 := (303 : ℤ) • psi397d φ P
  set P2 := (303 : ℤ) • psi397 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (303 * 38 : ℤ) = 1 + 29 * 397 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h397P, zsmul_zero, add_zero]
  have hk1 : psi397 φ P1 = 0 := by
    dsimp only [P1]; unfold psi397
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 303, mul_comm (6 : ℤ) 303,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (19 : ℤ) • psi397d φ P + (6 : ℤ) • φ (psi397d φ P) = psi397 φ (psi397d φ P) := rfl
    rw [this, hnorm2 P, h397P, zsmul_zero]
  have hk2 : psi397d φ P2 = 0 := by
    dsimp only [P2]; unfold psi397d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (19 : ℤ) 303, mul_comm (6 : ℤ) 303,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (19 : ℤ) • psi397 φ P - (6 : ℤ) • φ (psi397 φ P) = psi397d φ (psi397 φ P) := rfl
    rw [this, hnorm1 P, h397P, zsmul_zero]
  have ha1 : (6 : ℤ) • φ P1 = (-19 : ℤ) • P1 := by
    unfold psi397 at hk1
    calc (6 : ℤ) • φ P1 = ((19 : ℤ) • P1 + (6 : ℤ) • φ P1) - (19 : ℤ) • P1 := by abel
      _ = 0 - (19 : ℤ) • P1 := by rw [hk1]
      _ = (-19 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (6 : ℤ) • φ P2 = (19 : ℤ) • P2 := by
    unfold psi397d at hk2
    calc (6 : ℤ) • φ P2 = (19 : ℤ) • P2 - ((19 : ℤ) • P2 - (6 : ℤ) • φ P2) := by abel
      _ = (19 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (19 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B97E_2
