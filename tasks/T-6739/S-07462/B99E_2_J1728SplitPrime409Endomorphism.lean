import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B99E_2

def psi409 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P + (3 : ℤ) • φ P

def psi409d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (20 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 409` (`409 = 20^2 + 3^2`, trace `40`, Bezout `317*40 - 31*409 = 1`)
    CM Endomorphism `[20 + 3i]`, Dual `[20 - 3i]`, Cayley-Hamilton & Canonical `E[409]` Splitting Theorem. -/
theorem j1728_split_prime_409_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi409 φ P + psi409d φ P = (40 : ℤ) • P) ∧
    (∀ P : G, psi409d φ (psi409 φ P) = (409 : ℤ) • P ∧ psi409 φ (psi409d φ P) = (409 : ℤ) • P) ∧
    (∀ P : G, psi409 φ (psi409 φ P) - (40 : ℤ) • psi409 φ P + (409 : ℤ) • P = 0) ∧
    (∀ P : G, psi409 φ P = 0 → (409 : ℤ) • P = 0) ∧
    (∀ P : G, psi409d φ P = 0 → (409 : ℤ) • P = 0) ∧
    (∀ P : G, psi409 φ P = 0 → psi409d φ P = 0 → P = 0) ∧
    (∀ P : G, (409 : ℤ) • P = 0 →
      let P1 := (317 : ℤ) • psi409d φ P
      let P2 := (317 : ℤ) • psi409 φ P
      P = P1 + P2 ∧ psi409 φ P1 = 0 ∧ psi409d φ P2 = 0 ∧
      (3 : ℤ) • φ P1 = (-20 : ℤ) • P1 ∧ (3 : ℤ) • φ P2 = (20 : ℤ) • P2) := by
  have htr : ∀ P : G, psi409 φ P + psi409d φ P = (40 : ℤ) • P := fun P => by
    unfold psi409 psi409d
    have htr_eq : (40 : ℤ) • P = (20 : ℤ) • P + (20 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi409d φ (psi409 φ P) = (409 : ℤ) • P := fun P => by
    unfold psi409d psi409
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (409 : ℤ) • P = (400 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi409 φ (psi409d φ P) = (409 : ℤ) • P := fun P => by
    unfold psi409 psi409d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (409 : ℤ) • P = (400 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi409 φ (psi409 φ P) - (40 : ℤ) • psi409 φ P + (409 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi409 φ P)
    rw [hnorm1 P] at h1
    calc psi409 φ (psi409 φ P) - (40 : ℤ) • psi409 φ P + (409 : ℤ) • P
        = (psi409 φ (psi409 φ P) + (409 : ℤ) • P) - (40 : ℤ) • psi409 φ P := by abel
      _ = (40 : ℤ) • psi409 φ P - (40 : ℤ) • psi409 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi409 φ P = 0 → (409 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi409d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi409d φ P = 0 → (409 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi409; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi409 φ P = 0 → psi409d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h409P : (409 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (40 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 317 * 40 - 31 * 409 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (317 * 40 - 31 * 409 : ℤ) • P := by congr 1
      _ = (317 : ℤ) • ((40 : ℤ) • P) - (31 : ℤ) • ((409 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h409P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h409P
  set P1 := (317 : ℤ) • psi409d φ P
  set P2 := (317 : ℤ) • psi409 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (317 * 40 : ℤ) = 1 + 31 * 409 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h409P, zsmul_zero, add_zero]
  have hk1 : psi409 φ P1 = 0 := by
    dsimp only [P1]; unfold psi409
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 317, mul_comm (3 : ℤ) 317,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (20 : ℤ) • psi409d φ P + (3 : ℤ) • φ (psi409d φ P) = psi409 φ (psi409d φ P) := rfl
    rw [this, hnorm2 P, h409P, zsmul_zero]
  have hk2 : psi409d φ P2 = 0 := by
    dsimp only [P2]; unfold psi409d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (20 : ℤ) 317, mul_comm (3 : ℤ) 317,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (20 : ℤ) • psi409 φ P - (3 : ℤ) • φ (psi409 φ P) = psi409d φ (psi409 φ P) := rfl
    rw [this, hnorm1 P, h409P, zsmul_zero]
  have ha1 : (3 : ℤ) • φ P1 = (-20 : ℤ) • P1 := by
    unfold psi409 at hk1
    calc (3 : ℤ) • φ P1 = ((20 : ℤ) • P1 + (3 : ℤ) • φ P1) - (20 : ℤ) • P1 := by abel
      _ = 0 - (20 : ℤ) • P1 := by rw [hk1]
      _ = (-20 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (3 : ℤ) • φ P2 = (20 : ℤ) • P2 := by
    unfold psi409d at hk2
    calc (3 : ℤ) • φ P2 = (20 : ℤ) • P2 - ((20 : ℤ) • P2 - (3 : ℤ) • φ P2) := by abel
      _ = (20 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (20 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B99E_2
