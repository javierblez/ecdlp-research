import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B90E_2

def psi313 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + (12 : ℤ) • φ P

def psi313d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (12 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 313` (`313 = 13^2 + 12^2`, trace `26`, Bezout `301*26 - 25*313 = 1`)
    CM Endomorphism `[13 + 12i]`, Dual `[13 - 12i]`, Cayley-Hamilton & Canonical `E[313]` Splitting Theorem. -/
theorem j1728_split_prime_313_endomorphism
    {G : Type*} [AddCommGroup G] (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi313 φ P + psi313d φ P = (26 : ℤ) • P) ∧
    (∀ P : G, psi313d φ (psi313 φ P) = (313 : ℤ) • P ∧ psi313 φ (psi313d φ P) = (313 : ℤ) • P) ∧
    (∀ P : G, psi313 φ (psi313 φ P) - (26 : ℤ) • psi313 φ P + (313 : ℤ) • P = 0) ∧
    (∀ P : G, psi313 φ P = 0 → (313 : ℤ) • P = 0) ∧
    (∀ P : G, psi313d φ P = 0 → (313 : ℤ) • P = 0) ∧
    (∀ P : G, psi313 φ P = 0 → psi313d φ P = 0 → P = 0) ∧
    (∀ P : G, (313 : ℤ) • P = 0 →
      let P1 := (301 : ℤ) • psi313d φ P
      let P2 := (301 : ℤ) • psi313 φ P
      P = P1 + P2 ∧ psi313 φ P1 = 0 ∧ psi313d φ P2 = 0 ∧
      (12 : ℤ) • φ P1 = (-13 : ℤ) • P1 ∧ (12 : ℤ) • φ P2 = (13 : ℤ) • P2) := by
  have htr : ∀ P : G, psi313 φ P + psi313d φ P = (26 : ℤ) • P := fun P => by
    unfold psi313 psi313d
    have htr_eq : (26 : ℤ) • P = (13 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi313d φ (psi313 φ P) = (313 : ℤ) • P := fun P => by
    unfold psi313d psi313
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (313 : ℤ) • P = (169 : ℤ) • P + (144 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi313 φ (psi313d φ P) = (313 : ℤ) • P := fun P => by
    unfold psi313 psi313d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (313 : ℤ) • P = (169 : ℤ) • P + (144 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi313 φ (psi313 φ P) - (26 : ℤ) • psi313 φ P + (313 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi313 φ P)
    rw [hnorm1 P] at h1
    calc psi313 φ (psi313 φ P) - (26 : ℤ) • psi313 φ P + (313 : ℤ) • P
        = (psi313 φ (psi313 φ P) + (313 : ℤ) • P) - (26 : ℤ) • psi313 φ P := by abel
      _ = (26 : ℤ) • psi313 φ P - (26 : ℤ) • psi313 φ P := by rw [h1]
      _ = 0 := sub_self _
  have hinc1 : ∀ P : G, psi313 φ P = 0 → (313 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi313d; simp only [map_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi313d φ P = 0 → (313 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi313; simp only [map_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi313 φ P = 0 → psi313d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h313P : (313 : ℤ) • P = 0 := hinc1 P h1
    have htrP : (26 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    have hbez : (1 : ℤ) = 301 * 26 - 25 * 313 := by norm_num
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (301 * 26 - 25 * 313 : ℤ) • P := by congr 1
      _ = (301 : ℤ) • ((26 : ℤ) • P) - (25 : ℤ) • ((313 : ℤ) • P) := by
            rw [sub_zsmul, mul_zsmul, mul_zsmul]; abel
      _ = 0 := by rw [htrP, h313P, zsmul_zero, zsmul_zero, sub_self]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h313P
  set P1 := (301 : ℤ) • psi313d φ P
  set P2 := (301 : ℤ) • psi313 φ P
  have hsum : P = P1 + P2 := by
    dsimp only [P1, P2]
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (301 * 26 : ℤ) = 1 + 25 * 313 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h313P, zsmul_zero, add_zero]
  have hk1 : psi313 φ P1 = 0 := by
    dsimp only [P1]; unfold psi313
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 301, mul_comm (12 : ℤ) 301,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (13 : ℤ) • psi313d φ P + (12 : ℤ) • φ (psi313d φ P) = psi313 φ (psi313d φ P) := rfl
    rw [this, hnorm2 P, h313P, zsmul_zero]
  have hk2 : psi313d φ P2 = 0 := by
    dsimp only [P2]; unfold psi313d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 301, mul_comm (12 : ℤ) 301,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (13 : ℤ) • psi313 φ P - (12 : ℤ) • φ (psi313 φ P) = psi313d φ (psi313 φ P) := rfl
    rw [this, hnorm1 P, h313P, zsmul_zero]
  have ha1 : (12 : ℤ) • φ P1 = (-13 : ℤ) • P1 := by
    unfold psi313 at hk1
    calc (12 : ℤ) • φ P1 = ((13 : ℤ) • P1 + (12 : ℤ) • φ P1) - (13 : ℤ) • P1 := by abel
      _ = 0 - (13 : ℤ) • P1 := by rw [hk1]
      _ = (-13 : ℤ) • P1 := by rw [zero_sub, neg_zsmul]
  have ha2 : (12 : ℤ) • φ P2 = (13 : ℤ) • P2 := by
    unfold psi313d at hk2
    calc (12 : ℤ) • φ P2 = (13 : ℤ) • P2 - ((13 : ℤ) • P2 - (12 : ℤ) • φ P2) := by abel
      _ = (13 : ℤ) • P2 - 0 := by rw [hk2]
      _ = (13 : ℤ) • P2 := by abel
  exact ⟨hsum, hk1, hk2, ha1, ha2⟩

end B90E_2
