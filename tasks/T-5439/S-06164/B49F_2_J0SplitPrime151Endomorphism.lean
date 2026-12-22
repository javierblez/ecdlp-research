import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B49F_2

def psi151 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (14 : ℤ) • P + (5 : ℤ) • φ P

def psi151d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (9 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 151` CM Endomorphism `[14 + 5*ω]`, Dual `[9 - 5*ω]` & Canonical
    `E[151] = ker(ψ151) ⊕ ker(ψ151d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_151_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi151d φ (psi151 φ P) = (151 : ℤ) • P ∧
              psi151 φ (psi151d φ P) = (151 : ℤ) • P ∧
              psi151 φ P + psi151d φ P = (23 : ℤ) • P) ∧
    (∀ P : G, psi151 φ (psi151 φ P) - (23 : ℤ) • psi151 φ P + (151 : ℤ) • P = 0) ∧
    (∀ P : G, (151 : ℤ) • P = 0 →
      let P1 := (46 : ℤ) • psi151d φ P
      let P2 := (46 : ℤ) • psi151 φ P
      P = P1 + P2 ∧ psi151 φ P1 = 0 ∧ psi151d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi151 φ Q1 = 0 → psi151d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi151 φ (P + Q) = psi151 φ P + psi151 φ Q := fun P Q => by
    unfold psi151; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi151d φ (P + Q) = psi151d φ P + psi151d φ Q := fun P Q => by
    unfold psi151d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi151 φ (k • P) = k • psi151 φ P := fun k P => by
    unfold psi151; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (14 : ℤ) k, mul_comm (5 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi151d φ (k • P) = k • psi151d φ P := fun k P => by
    unfold psi151d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (9 : ℤ) k, mul_comm (5 : ℤ) k]
  have hnorm1 : ∀ P : G, psi151d φ (psi151 φ P) = (151 : ℤ) • P := fun P => by
    unfold psi151d psi151
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h151 : (151 : ℤ) • P = (126 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h70 : (70 : ℤ) • φ P = (45 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h151, h70]; abel
  have hnorm2 : ∀ P : G, psi151 φ (psi151d φ P) = (151 : ℤ) • P := fun P => by
    unfold psi151 psi151d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h151 : (151 : ℤ) • P = (126 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h70 : (70 : ℤ) • φ P = (45 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h151, h70]; abel
  have htr : ∀ P : G, psi151 φ P + psi151d φ P = (23 : ℤ) • P := fun P => by
    unfold psi151 psi151d
    have h23 : (23 : ℤ) • P = (14 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h23]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi151 φ P)
    rw [hnorm1 P] at h1
    calc psi151 φ (psi151 φ P) - (23 : ℤ) • psi151 φ P + (151 : ℤ) • P
        = (psi151 φ (psi151 φ P) + (151 : ℤ) • P) - (23 : ℤ) • psi151 φ P := by abel
      _ = (23 : ℤ) • psi151 φ P - (23 : ℤ) • psi151 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h151
    dsimp only
    have hsum : (46 : ℤ) • psi151d φ P + (46 : ℤ) • psi151 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (46 * 23 : ℤ) = 1 + 7 * 151 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h151, zsmul_zero, add_zero]
    have hk1 : psi151 φ ((46 : ℤ) • psi151d φ P) = 0 := by rw [hsmul1, hnorm2 P, h151, zsmul_zero]
    have hk2 : psi151d φ ((46 : ℤ) • psi151 φ P) = 0 := by rw [hsmul2, hnorm1 P, h151, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_151 : (151 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi151d; simp [zsmul_zero]
    have hQ2_151 : (151 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi151; simp [zsmul_zero]
    have hd1 : psi151d φ P = (23 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi151 φ P = (23 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (46 * 23 : ℤ) = 1 + 7 * 151 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_151, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (46 * 23 : ℤ) = 1 + 7 * 151 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_151, zsmul_zero, add_zero]

end B49F_2
