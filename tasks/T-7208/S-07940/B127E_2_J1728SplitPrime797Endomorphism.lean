import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B127E_2

def psi797 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P + (11 : ℤ) • φ P

def psi797d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (26 : ℤ) • P - (11 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 797` (`797 = 26^2 + 11^2`, trace `52`, Bezout `46*52 - 3*797 = 1`)
    CM Endomorphism `[26 + 11i]`, Dual `[26 - 11i]`, Cayley-Hamilton & Canonical `E[797]` Splitting Theorem. -/
theorem j1728_split_prime_797_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi797 φ P + psi797d φ P = (52 : ℤ) • P) ∧
    (∀ P : G, psi797d φ (psi797 φ P) = (797 : ℤ) • P ∧ psi797 φ (psi797d φ P) = (797 : ℤ) • P) ∧
    (∀ P : G, psi797 φ (psi797 φ P) - (52 : ℤ) • psi797 φ P + (797 : ℤ) • P = 0) ∧
    (∀ P : G, psi797 φ P = 0 → (797 : ℤ) • P = 0) ∧
    (∀ P : G, psi797d φ P = 0 → (797 : ℤ) • P = 0) ∧
    (∀ P : G, psi797 φ P = 0 → psi797d φ P = 0 → P = 0) ∧
    (∀ P : G, (797 : ℤ) • P = 0 →
      let P1 := (46 : ℤ) • psi797d φ P
      let P2 := (46 : ℤ) • psi797 φ P
      P = P1 + P2 ∧ psi797 φ P1 = 0 ∧ psi797d φ P2 = 0 ∧
      (11 : ℤ) • φ P1 = (-26 : ℤ) • P1 ∧ (11 : ℤ) • φ P2 = (26 : ℤ) • P2) := by
  have htr : ∀ P : G, psi797 φ P + psi797d φ P = (52 : ℤ) • P := fun P => by
    unfold psi797 psi797d
    have htr_eq : (52 : ℤ) • P = (26 : ℤ) • P + (26 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi797d φ (psi797 φ P) = (797 : ℤ) • P := fun P => by
    unfold psi797d psi797
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (797 : ℤ) • P = (676 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi797 φ (psi797d φ P) = (797 : ℤ) • P := fun P => by
    unfold psi797 psi797d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (797 : ℤ) • P = (676 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi797 φ (psi797 φ P) - (52 : ℤ) • psi797 φ P + (797 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi797 φ P)
    rw [hnorm1 P] at h1
    calc psi797 φ (psi797 φ P) - (52 : ℤ) • psi797 φ P + (797 : ℤ) • P
        = (psi797 φ (psi797 φ P) + (797 : ℤ) • P) - (52 : ℤ) • psi797 φ P := by abel
      _ = (52 : ℤ) • psi797 φ P - (52 : ℤ) • psi797 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi797 φ P = 0 → (797 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi797d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi797d φ P = 0 → (797 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi797; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi797 φ P = 0 → psi797d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h797P : (797 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (52 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 46 * 52 - 3 * 797 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (46 * 52 - 3 * 797 : ℤ) • P := by congr 1
      _ = (46 : ℤ) • ((52 : ℤ) • P) - (3 : ℤ) • ((797 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h797P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h797P
  set P1 := (46 : ℤ) • psi797d φ P
  set P2 := (46 : ℤ) • psi797 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (46 * 52 : ℤ) = 1 + 3 * 797 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h797P, zsmul_zero, add_zero]
  have hk1 : psi797 φ P1 = 0 := by
    dsimp only [P1]; unfold psi797
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 46, mul_comm (11 : ℤ) 46,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (26 : ℤ) • psi797d φ P + (11 : ℤ) • φ (psi797d φ P) = psi797 φ (psi797d φ P) := rfl
    rw [this, hnorm2 P, h797P, zsmul_zero]
  have hk2 : psi797d φ P2 = 0 := by
    dsimp only [P2]; unfold psi797d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (26 : ℤ) 46, mul_comm (11 : ℤ) 46,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (26 : ℤ) • psi797 φ P - (11 : ℤ) • φ (psi797 φ P) = psi797d φ (psi797 φ P) := rfl
    rw [this, hnorm1 P, h797P, zsmul_zero]
  have ha1 : (11 : ℤ) • φ P1 = (-26 : ℤ) • P1 := by
    unfold psi797 at hk1
    calc (11 : ℤ) • φ P1 = ((26 : ℤ) • P1 + (11 : ℤ) • φ P1) - (26 : ℤ) • P1 := by abel
      _ = 0 - (26 : ℤ) • P1 := by rw [hk1]
      _ = (-26 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (11 : ℤ) • φ P2 = (26 : ℤ) • P2 := by
    unfold psi797d at hk2
    calc (11 : ℤ) • φ P2 = (26 : ℤ) • P2 - ((26 : ℤ) • P2 - (11 : ℤ) • φ P2) := by abel
      _ = (26 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (26 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B127E_2
