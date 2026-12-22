import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B82E_2

def psi229 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P + (2 : ℤ) • φ P

def psi229d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 229` (`229 = 15^2 + 2^2`, trace `30`, Bezout `84*30 - 11*229 = 1`)
    CM Endomorphism `[15 + 2i]`, Dual `[15 - 2i]`, Cayley-Hamilton & Canonical `E[229]` Splitting Theorem. -/
theorem j1728_split_prime_229_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi229 φ P + psi229d φ P = (30 : ℤ) • P) ∧
    (∀ P : G, psi229d φ (psi229 φ P) = (229 : ℤ) • P ∧ psi229 φ (psi229d φ P) = (229 : ℤ) • P) ∧
    (∀ P : G, psi229 φ (psi229 φ P) - (30 : ℤ) • psi229 φ P + (229 : ℤ) • P = 0) ∧
    (∀ P : G, psi229 φ P = 0 → (229 : ℤ) • P = 0) ∧
    (∀ P : G, psi229d φ P = 0 → (229 : ℤ) • P = 0) ∧
    (∀ P : G, psi229 φ P = 0 → psi229d φ P = 0 → P = 0) ∧
    (∀ P : G, (229 : ℤ) • P = 0 →
      let P1 := (84 : ℤ) • psi229d φ P
      let P2 := (84 : ℤ) • psi229 φ P
      P = P1 + P2 ∧ psi229 φ P1 = 0 ∧ psi229d φ P2 = 0 ∧
      (2 : ℤ) • φ P1 = (-15 : ℤ) • P1 ∧ (2 : ℤ) • φ P2 = (15 : ℤ) • P2) := by
  have htr : ∀ P : G, psi229 φ P + psi229d φ P = (30 : ℤ) • P := fun P => by
    unfold psi229 psi229d
    have htr_eq : (30 : ℤ) • P = (15 : ℤ) • P + (15 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi229d φ (psi229 φ P) = (229 : ℤ) • P := fun P => by
    unfold psi229d psi229
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (229 : ℤ) • P = (225 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi229 φ (psi229d φ P) = (229 : ℤ) • P := fun P => by
    unfold psi229 psi229d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (229 : ℤ) • P = (225 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi229 φ (psi229 φ P) - (30 : ℤ) • psi229 φ P + (229 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi229 φ P)
    rw [hnorm1 P] at h1
    calc psi229 φ (psi229 φ P) - (30 : ℤ) • psi229 φ P + (229 : ℤ) • P
        = (psi229 φ (psi229 φ P) + (229 : ℤ) • P) - (30 : ℤ) • psi229 φ P := by abel
      _ = (30 : ℤ) • psi229 φ P - (30 : ℤ) • psi229 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi229 φ P = 0 → (229 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi229d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi229d φ P = 0 → (229 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi229; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi229 φ P = 0 → psi229d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h229P : (229 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (30 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 84 * 30 - 11 * 229 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (84 * 30 - 11 * 229 : ℤ) • P := by rw [hbez]
      _ = (84 : ℤ) • ((30 : ℤ) • P) - (11 : ℤ) • ((229 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h229P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h229P
  set P1 := (84 : ℤ) • psi229d φ P
  set P2 := (84 : ℤ) • psi229 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (84 * 30 : ℤ) = 1 + 11 * 229 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h229P, zsmul_zero, add_zero]
  have hk1 : psi229 φ P1 = 0 := by
    dsimp only [P1]; unfold psi229
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 84, mul_comm (2 : ℤ) 84,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (15 : ℤ) • psi229d φ P + (2 : ℤ) • φ (psi229d φ P) = psi229 φ (psi229d φ P) := rfl
    rw [this, hnorm2 P, h229P, zsmul_zero]
  have hk2 : psi229d φ P2 = 0 := by
    dsimp only [P2]; unfold psi229d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 84, mul_comm (2 : ℤ) 84,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (15 : ℤ) • psi229 φ P - (2 : ℤ) • φ (psi229 φ P) = psi229d φ (psi229 φ P) := rfl
    rw [this, hnorm1 P, h229P, zsmul_zero]
  have ha1 : (2 : ℤ) • φ P1 = (-15 : ℤ) • P1 := by
    unfold psi229 at hk1
    calc (2 : ℤ) • φ P1 = ((15 : ℤ) • P1 + (2 : ℤ) • φ P1) - (15 : ℤ) • P1 := by abel
      _ = 0 - (15 : ℤ) • P1 := by rw [hk1]
      _ = (-15 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (2 : ℤ) • φ P2 = (15 : ℤ) • P2 := by
    unfold psi229d at hk2
    calc (2 : ℤ) • φ P2 = (15 : ℤ) • P2 - ((15 : ℤ) • P2 - (2 : ℤ) • φ P2) := by abel
      _ = (15 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (15 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B82E_2
