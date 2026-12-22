import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B79E_2

def psi181 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P + (9 : ℤ) • φ P

def psi181d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P - (9 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 181` (`181 = 10^2 + 9^2`, trace `20`, Bezout `172*20 - 19*181 = 1`)
    CM Endomorphism `[10 + 9i]`, Dual `[10 - 9i]`, Cayley-Hamilton & Canonical `E[181]` Splitting Theorem. -/
theorem j1728_split_prime_181_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi181 φ P + psi181d φ P = (20 : ℤ) • P) ∧
    (∀ P : G, psi181d φ (psi181 φ P) = (181 : ℤ) • P ∧ psi181 φ (psi181d φ P) = (181 : ℤ) • P) ∧
    (∀ P : G, psi181 φ (psi181 φ P) - (20 : ℤ) • psi181 φ P + (181 : ℤ) • P = 0) ∧
    (∀ P : G, psi181 φ P = 0 → (181 : ℤ) • P = 0) ∧
    (∀ P : G, psi181d φ P = 0 → (181 : ℤ) • P = 0) ∧
    (∀ P : G, psi181 φ P = 0 → psi181d φ P = 0 → P = 0) ∧
    (∀ P : G, (181 : ℤ) • P = 0 →
      let P1 := (172 : ℤ) • psi181d φ P
      let P2 := (172 : ℤ) • psi181 φ P
      P = P1 + P2 ∧ psi181 φ P1 = 0 ∧ psi181d φ P2 = 0 ∧
      (9 : ℤ) • φ P1 = (-10 : ℤ) • P1 ∧ (9 : ℤ) • φ P2 = (10 : ℤ) • P2) := by
  have htr : ∀ P : G, psi181 φ P + psi181d φ P = (20 : ℤ) • P := fun P => by
    unfold psi181 psi181d
    have htr_eq : (20 : ℤ) • P = (10 : ℤ) • P + (10 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi181d φ (psi181 φ P) = (181 : ℤ) • P := fun P => by
    unfold psi181d psi181
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (181 : ℤ) • P = (100 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi181 φ (psi181d φ P) = (181 : ℤ) • P := fun P => by
    unfold psi181 psi181d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (181 : ℤ) • P = (100 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi181 φ (psi181 φ P) - (20 : ℤ) • psi181 φ P + (181 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi181 φ P)
    rw [hnorm1 P] at h1
    calc psi181 φ (psi181 φ P) - (20 : ℤ) • psi181 φ P + (181 : ℤ) • P
        = (psi181 φ (psi181 φ P) + (181 : ℤ) • P) - (20 : ℤ) • psi181 φ P := by abel
      _ = (20 : ℤ) • psi181 φ P - (20 : ℤ) • psi181 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi181 φ P = 0 → (181 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi181d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi181d φ P = 0 → (181 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi181; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi181 φ P = 0 → psi181d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h181P : (181 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (20 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 172 * 20 - 19 * 181 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (172 * 20 - 19 * 181 : ℤ) • P := by rw [hbez]
      _ = (172 : ℤ) • ((20 : ℤ) • P) - (19 : ℤ) • ((181 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h181P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h181P
  set P1 := (172 : ℤ) • psi181d φ P
  set P2 := (172 : ℤ) • psi181 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (172 * 20 : ℤ) = 1 + 19 * 181 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h181P, zsmul_zero, add_zero]
  have hk1 : psi181 φ P1 = 0 := by
    dsimp only [P1]; unfold psi181
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 172, mul_comm (9 : ℤ) 172,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (10 : ℤ) • psi181d φ P + (9 : ℤ) • φ (psi181d φ P) = psi181 φ (psi181d φ P) := rfl
    rw [this, hnorm2 P, h181P, zsmul_zero]
  have hk2 : psi181d φ P2 = 0 := by
    dsimp only [P2]; unfold psi181d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 172, mul_comm (9 : ℤ) 172,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (10 : ℤ) • psi181 φ P - (9 : ℤ) • φ (psi181 φ P) = psi181d φ (psi181 φ P) := rfl
    rw [this, hnorm1 P, h181P, zsmul_zero]
  have ha1 : (9 : ℤ) • φ P1 = (-10 : ℤ) • P1 := by
    unfold psi181 at hk1
    calc (9 : ℤ) • φ P1 = ((10 : ℤ) • P1 + (9 : ℤ) • φ P1) - (10 : ℤ) • P1 := by abel
      _ = 0 - (10 : ℤ) • P1 := by rw [hk1]
      _ = (-10 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (9 : ℤ) • φ P2 = (10 : ℤ) • P2 := by
    unfold psi181d at hk2
    calc (9 : ℤ) • φ P2 = (10 : ℤ) • P2 - ((10 : ℤ) • P2 - (9 : ℤ) • φ P2) := by abel
      _ = (10 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (10 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B79E_2
