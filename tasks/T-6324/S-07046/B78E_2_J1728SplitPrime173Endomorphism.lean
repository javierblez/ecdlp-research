import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B78E_2

def psi173 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + (2 : ℤ) • φ P

def psi173d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 173` (`173 = 13^2 + 2^2`, trace `26`, Bezout `20*26 - 3*173 = 1`)
    CM Endomorphism `[13 + 2i]`, Dual `[13 - 2i]`, Cayley-Hamilton & Canonical `E[173]` Splitting Theorem. -/
theorem j1728_split_prime_173_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi173 φ P + psi173d φ P = (26 : ℤ) • P) ∧
    (∀ P : G, psi173d φ (psi173 φ P) = (173 : ℤ) • P ∧ psi173 φ (psi173d φ P) = (173 : ℤ) • P) ∧
    (∀ P : G, psi173 φ (psi173 φ P) - (26 : ℤ) • psi173 φ P + (173 : ℤ) • P = 0) ∧
    (∀ P : G, psi173 φ P = 0 → (173 : ℤ) • P = 0) ∧
    (∀ P : G, psi173d φ P = 0 → (173 : ℤ) • P = 0) ∧
    (∀ P : G, psi173 φ P = 0 → psi173d φ P = 0 → P = 0) ∧
    (∀ P : G, (173 : ℤ) • P = 0 →
      let P1 := (20 : ℤ) • psi173d φ P
      let P2 := (20 : ℤ) • psi173 φ P
      P = P1 + P2 ∧ psi173 φ P1 = 0 ∧ psi173d φ P2 = 0 ∧
      (2 : ℤ) • φ P1 = (-13 : ℤ) • P1 ∧ (2 : ℤ) • φ P2 = (13 : ℤ) • P2) := by
  have htr : ∀ P : G, psi173 φ P + psi173d φ P = (26 : ℤ) • P := fun P => by
    unfold psi173 psi173d
    have htr_eq : (26 : ℤ) • P = (13 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi173d φ (psi173 φ P) = (173 : ℤ) • P := fun P => by
    unfold psi173d psi173
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (173 : ℤ) • P = (169 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi173 φ (psi173d φ P) = (173 : ℤ) • P := fun P => by
    unfold psi173 psi173d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (173 : ℤ) • P = (169 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi173 φ (psi173 φ P) - (26 : ℤ) • psi173 φ P + (173 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi173 φ P)
    rw [hnorm1 P] at h1
    calc psi173 φ (psi173 φ P) - (26 : ℤ) • psi173 φ P + (173 : ℤ) • P
        = (psi173 φ (psi173 φ P) + (173 : ℤ) • P) - (26 : ℤ) • psi173 φ P := by abel
      _ = (26 : ℤ) • psi173 φ P - (26 : ℤ) • psi173 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi173 φ P = 0 → (173 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi173d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi173d φ P = 0 → (173 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi173; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi173 φ P = 0 → psi173d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h173P : (173 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (26 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 20 * 26 - 3 * 173 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (20 * 26 - 3 * 173 : ℤ) • P := by rw [hbez]
      _ = (20 : ℤ) • ((26 : ℤ) • P) - (3 : ℤ) • ((173 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h173P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h173P
  set P1 := (20 : ℤ) • psi173d φ P
  set P2 := (20 : ℤ) • psi173 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (20 * 26 : ℤ) = 1 + 3 * 173 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h173P, zsmul_zero, add_zero]
  have hk1 : psi173 φ P1 = 0 := by
    dsimp only [P1]; unfold psi173
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 20, mul_comm (2 : ℤ) 20,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (13 : ℤ) • psi173d φ P + (2 : ℤ) • φ (psi173d φ P) = psi173 φ (psi173d φ P) := rfl
    rw [this, hnorm2 P, h173P, zsmul_zero]
  have hk2 : psi173d φ P2 = 0 := by
    dsimp only [P2]; unfold psi173d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 20, mul_comm (2 : ℤ) 20,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (13 : ℤ) • psi173 φ P - (2 : ℤ) • φ (psi173 φ P) = psi173d φ (psi173 φ P) := rfl
    rw [this, hnorm1 P, h173P, zsmul_zero]
  have ha1 : (2 : ℤ) • φ P1 = (-13 : ℤ) • P1 := by
    unfold psi173 at hk1
    calc (2 : ℤ) • φ P1 = ((13 : ℤ) • P1 + (2 : ℤ) • φ P1) - (13 : ℤ) • P1 := by abel
      _ = 0 - (13 : ℤ) • P1 := by rw [hk1]
      _ = (-13 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (2 : ℤ) • φ P2 = (13 : ℤ) • P2 := by
    unfold psi173d at hk2
    calc (2 : ℤ) • φ P2 = (13 : ℤ) • P2 - ((13 : ℤ) • P2 - (2 : ℤ) • φ P2) := by abel
      _ = (13 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (13 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B78E_2
