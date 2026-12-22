import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B86E_2

def psi269 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + (10 : ℤ) • φ P

def psi269d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (10 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 269` (`269 = 13^2 + 10^2`, trace `26`, Bezout `238*26 - 23*269 = 1`)
    CM Endomorphism `[13 + 10i]`, Dual `[13 - 10i]`, Cayley-Hamilton & Canonical `E[269]` Splitting Theorem. -/
theorem j1728_split_prime_269_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi269 φ P + psi269d φ P = (26 : ℤ) • P) ∧
    (∀ P : G, psi269d φ (psi269 φ P) = (269 : ℤ) • P ∧ psi269 φ (psi269d φ P) = (269 : ℤ) • P) ∧
    (∀ P : G, psi269 φ (psi269 φ P) - (26 : ℤ) • psi269 φ P + (269 : ℤ) • P = 0) ∧
    (∀ P : G, psi269 φ P = 0 → (269 : ℤ) • P = 0) ∧
    (∀ P : G, psi269d φ P = 0 → (269 : ℤ) • P = 0) ∧
    (∀ P : G, psi269 φ P = 0 → psi269d φ P = 0 → P = 0) ∧
    (∀ P : G, (269 : ℤ) • P = 0 →
      let P1 := (238 : ℤ) • psi269d φ P
      let P2 := (238 : ℤ) • psi269 φ P
      P = P1 + P2 ∧ psi269 φ P1 = 0 ∧ psi269d φ P2 = 0 ∧
      (10 : ℤ) • φ P1 = (-13 : ℤ) • P1 ∧ (10 : ℤ) • φ P2 = (13 : ℤ) • P2) := by
  have htr : ∀ P : G, psi269 φ P + psi269d φ P = (26 : ℤ) • P := fun P => by
    unfold psi269 psi269d
    have htr_eq : (26 : ℤ) • P = (13 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi269d φ (psi269 φ P) = (269 : ℤ) • P := fun P => by
    unfold psi269d psi269
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (269 : ℤ) • P = (169 : ℤ) • P + (100 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi269 φ (psi269d φ P) = (269 : ℤ) • P := fun P => by
    unfold psi269 psi269d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (269 : ℤ) • P = (169 : ℤ) • P + (100 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi269 φ (psi269 φ P) - (26 : ℤ) • psi269 φ P + (269 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi269 φ P)
    rw [hnorm1 P] at h1
    calc psi269 φ (psi269 φ P) - (26 : ℤ) • psi269 φ P + (269 : ℤ) • P
        = (psi269 φ (psi269 φ P) + (269 : ℤ) • P) - (26 : ℤ) • psi269 φ P := by abel
      _ = (26 : ℤ) • psi269 φ P - (26 : ℤ) • psi269 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi269 φ P = 0 → (269 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi269d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi269d φ P = 0 → (269 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi269; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi269 φ P = 0 → psi269d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h269P : (269 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (26 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 238 * 26 - 23 * 269 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (238 * 26 - 23 * 269 : ℤ) • P := by congr 1
      _ = (238 : ℤ) • ((26 : ℤ) • P) - (23 : ℤ) • ((269 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h269P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h269P
  set P1 := (238 : ℤ) • psi269d φ P
  set P2 := (238 : ℤ) • psi269 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (238 * 26 : ℤ) = 1 + 23 * 269 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h269P, zsmul_zero, add_zero]
  have hk1 : psi269 φ P1 = 0 := by
    dsimp only [P1]; unfold psi269
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 238, mul_comm (10 : ℤ) 238,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (13 : ℤ) • psi269d φ P + (10 : ℤ) • φ (psi269d φ P) = psi269 φ (psi269d φ P) := rfl
    rw [this, hnorm2 P, h269P, zsmul_zero]
  have hk2 : psi269d φ P2 = 0 := by
    dsimp only [P2]; unfold psi269d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 238, mul_comm (10 : ℤ) 238,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (13 : ℤ) • psi269 φ P - (10 : ℤ) • φ (psi269 φ P) = psi269d φ (psi269 φ P) := rfl
    rw [this, hnorm1 P, h269P, zsmul_zero]
  have ha1 : (10 : ℤ) • φ P1 = (-13 : ℤ) • P1 := by
    unfold psi269 at hk1
    calc (10 : ℤ) • φ P1 = ((13 : ℤ) • P1 + (10 : ℤ) • φ P1) - (13 : ℤ) • P1 := by abel
      _ = 0 - (13 : ℤ) • P1 := by rw [hk1]
      _ = (-13 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (10 : ℤ) • φ P2 = (13 : ℤ) • P2 := by
    unfold psi269d at hk2
    calc (10 : ℤ) • φ P2 = (13 : ℤ) • P2 - ((13 : ℤ) • P2 - (10 : ℤ) • φ P2) := by abel
      _ = (13 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (13 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B86E_2
