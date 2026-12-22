import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B92E_2

def psi337 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P + (9 : ℤ) • φ P

def psi337d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P - (9 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 337` (`337 = 16^2 + 9^2`, trace `32`, Bezout `158*32 - 15*337 = 1`)
    CM Endomorphism `[16 + 9i]`, Dual `[16 - 9i]`, Cayley-Hamilton & Canonical `E[337]` Splitting Theorem. -/
theorem j1728_split_prime_337_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi337 φ P + psi337d φ P = (32 : ℤ) • P) ∧
    (∀ P : G, psi337d φ (psi337 φ P) = (337 : ℤ) • P ∧ psi337 φ (psi337d φ P) = (337 : ℤ) • P) ∧
    (∀ P : G, psi337 φ (psi337 φ P) - (32 : ℤ) • psi337 φ P + (337 : ℤ) • P = 0) ∧
    (∀ P : G, psi337 φ P = 0 → (337 : ℤ) • P = 0) ∧
    (∀ P : G, psi337d φ P = 0 → (337 : ℤ) • P = 0) ∧
    (∀ P : G, psi337 φ P = 0 → psi337d φ P = 0 → P = 0) ∧
    (∀ P : G, (337 : ℤ) • P = 0 →
      let P1 := (158 : ℤ) • psi337d φ P
      let P2 := (158 : ℤ) • psi337 φ P
      P = P1 + P2 ∧ psi337 φ P1 = 0 ∧ psi337d φ P2 = 0 ∧
      (9 : ℤ) • φ P1 = (-16 : ℤ) • P1 ∧ (9 : ℤ) • φ P2 = (16 : ℤ) • P2) := by
  have htr : ∀ P : G, psi337 φ P + psi337d φ P = (32 : ℤ) • P := fun P => by
    unfold psi337 psi337d
    have htr_eq : (32 : ℤ) • P = (16 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi337d φ (psi337 φ P) = (337 : ℤ) • P := fun P => by
    unfold psi337d psi337
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (337 : ℤ) • P = (256 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi337 φ (psi337d φ P) = (337 : ℤ) • P := fun P => by
    unfold psi337 psi337d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (337 : ℤ) • P = (256 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi337 φ (psi337 φ P) - (32 : ℤ) • psi337 φ P + (337 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi337 φ P)
    rw [hnorm1 P] at h1
    calc psi337 φ (psi337 φ P) - (32 : ℤ) • psi337 φ P + (337 : ℤ) • P
        = (psi337 φ (psi337 φ P) + (337 : ℤ) • P) - (32 : ℤ) • psi337 φ P := by abel
      _ = (32 : ℤ) • psi337 φ P - (32 : ℤ) • psi337 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi337 φ P = 0 → (337 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi337d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi337d φ P = 0 → (337 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi337; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi337 φ P = 0 → psi337d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h337P : (337 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (32 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 158 * 32 - 15 * 337 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (158 * 32 - 15 * 337 : ℤ) • P := by congr 1
      _ = (158 : ℤ) • ((32 : ℤ) • P) - (15 : ℤ) • ((337 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h337P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h337P
  set P1 := (158 : ℤ) • psi337d φ P
  set P2 := (158 : ℤ) • psi337 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (158 * 32 : ℤ) = 1 + 15 * 337 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h337P, zsmul_zero, add_zero]
  have hk1 : psi337 φ P1 = 0 := by
    dsimp only [P1]; unfold psi337
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 158, mul_comm (9 : ℤ) 158,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (16 : ℤ) • psi337d φ P + (9 : ℤ) • φ (psi337d φ P) = psi337 φ (psi337d φ P) := rfl
    rw [this, hnorm2 P, h337P, zsmul_zero]
  have hk2 : psi337d φ P2 = 0 := by
    dsimp only [P2]; unfold psi337d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 158, mul_comm (9 : ℤ) 158,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (16 : ℤ) • psi337 φ P - (9 : ℤ) • φ (psi337 φ P) = psi337d φ (psi337 φ P) := rfl
    rw [this, hnorm1 P, h337P, zsmul_zero]
  have ha1 : (9 : ℤ) • φ P1 = (-16 : ℤ) • P1 := by
    unfold psi337 at hk1
    calc (9 : ℤ) • φ P1 = ((16 : ℤ) • P1 + (9 : ℤ) • φ P1) - (16 : ℤ) • P1 := by abel
      _ = 0 - (16 : ℤ) • P1 := by rw [hk1]
      _ = (-16 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (9 : ℤ) • φ P2 = (16 : ℤ) • P2 := by
    unfold psi337d at hk2
    calc (9 : ℤ) • φ P2 = (16 : ℤ) • P2 - ((16 : ℤ) • P2 - (9 : ℤ) • φ P2) := by abel
      _ = (16 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (16 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B92E_2
