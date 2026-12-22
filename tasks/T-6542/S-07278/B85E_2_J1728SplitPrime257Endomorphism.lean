import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B85E_2

def psi257 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P + (1 : ℤ) • φ P

def psi257d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P - (1 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 257` (`257 = 16^2 + 1^2`, trace `32`, Bezout `249*32 - 31*257 = 1`)
    CM Endomorphism `[16 + 1i]`, Dual `[16 - 1i]`, Cayley-Hamilton & Canonical `E[257]` Splitting Theorem. -/
theorem j1728_split_prime_257_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi257 φ P + psi257d φ P = (32 : ℤ) • P) ∧
    (∀ P : G, psi257d φ (psi257 φ P) = (257 : ℤ) • P ∧ psi257 φ (psi257d φ P) = (257 : ℤ) • P) ∧
    (∀ P : G, psi257 φ (psi257 φ P) - (32 : ℤ) • psi257 φ P + (257 : ℤ) • P = 0) ∧
    (∀ P : G, psi257 φ P = 0 → (257 : ℤ) • P = 0) ∧
    (∀ P : G, psi257d φ P = 0 → (257 : ℤ) • P = 0) ∧
    (∀ P : G, psi257 φ P = 0 → psi257d φ P = 0 → P = 0) ∧
    (∀ P : G, (257 : ℤ) • P = 0 →
      let P1 := (249 : ℤ) • psi257d φ P
      let P2 := (249 : ℤ) • psi257 φ P
      P = P1 + P2 ∧ psi257 φ P1 = 0 ∧ psi257d φ P2 = 0 ∧
      (1 : ℤ) • φ P1 = (-16 : ℤ) • P1 ∧ (1 : ℤ) • φ P2 = (16 : ℤ) • P2) := by
  have htr : ∀ P : G, psi257 φ P + psi257d φ P = (32 : ℤ) • P := fun P => by
    unfold psi257 psi257d
    have htr_eq : (32 : ℤ) • P = (16 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi257d φ (psi257 φ P) = (257 : ℤ) • P := fun P => by
    unfold psi257d psi257
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (257 : ℤ) • P = (256 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi257 φ (psi257d φ P) = (257 : ℤ) • P := fun P => by
    unfold psi257 psi257d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (257 : ℤ) • P = (256 : ℤ) • P + (1 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi257 φ (psi257 φ P) - (32 : ℤ) • psi257 φ P + (257 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi257 φ P)
    rw [hnorm1 P] at h1
    calc psi257 φ (psi257 φ P) - (32 : ℤ) • psi257 φ P + (257 : ℤ) • P
        = (psi257 φ (psi257 φ P) + (257 : ℤ) • P) - (32 : ℤ) • psi257 φ P := by abel
      _ = (32 : ℤ) • psi257 φ P - (32 : ℤ) • psi257 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi257 φ P = 0 → (257 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi257d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi257d φ P = 0 → (257 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi257; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi257 φ P = 0 → psi257d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h257P : (257 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (32 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 249 * 32 - 31 * 257 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (249 * 32 - 31 * 257 : ℤ) • P := by congr 1
      _ = (249 : ℤ) • ((32 : ℤ) • P) - (31 : ℤ) • ((257 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h257P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h257P
  set P1 := (249 : ℤ) • psi257d φ P
  set P2 := (249 : ℤ) • psi257 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (249 * 32 : ℤ) = 1 + 31 * 257 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h257P, zsmul_zero, add_zero]
  have hk1 : psi257 φ P1 = 0 := by
    dsimp only [P1]; unfold psi257
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 249, mul_comm (1 : ℤ) 249,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (16 : ℤ) • psi257d φ P + (1 : ℤ) • φ (psi257d φ P) = psi257 φ (psi257d φ P) := rfl
    rw [this, hnorm2 P, h257P, zsmul_zero]
  have hk2 : psi257d φ P2 = 0 := by
    dsimp only [P2]; unfold psi257d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) 249, mul_comm (1 : ℤ) 249,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (16 : ℤ) • psi257 φ P - (1 : ℤ) • φ (psi257 φ P) = psi257d φ (psi257 φ P) := rfl
    rw [this, hnorm1 P, h257P, zsmul_zero]
  have ha1 : (1 : ℤ) • φ P1 = (-16 : ℤ) • P1 := by
    unfold psi257 at hk1
    calc (1 : ℤ) • φ P1 = ((16 : ℤ) • P1 + (1 : ℤ) • φ P1) - (16 : ℤ) • P1 := by abel
      _ = 0 - (16 : ℤ) • P1 := by rw [hk1]
      _ = (-16 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (1 : ℤ) • φ P2 = (16 : ℤ) • P2 := by
    unfold psi257d at hk2
    calc (1 : ℤ) • φ P2 = (16 : ℤ) • P2 - ((16 : ℤ) • P2 - (1 : ℤ) • φ P2) := by abel
      _ = (16 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (16 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B85E_2
