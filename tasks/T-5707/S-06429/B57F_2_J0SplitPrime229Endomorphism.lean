import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B57F_2

def psi229 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P + (5 : ℤ) • φ P

def psi229d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 229` CM Endomorphism `[17 + 5ω]`, Dual `[12 - 5ω]` & Canonical
    `E[229] = ker(ψ229) ⊕ ker(ψ229d)` Direct-Sum Splitting Theorem (`79*29 - 10*229 = 1`). -/
theorem j0_split_prime_229_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi229d φ (psi229 φ P) = (229 : ℤ) • P ∧
              psi229 φ (psi229d φ P) = (229 : ℤ) • P ∧
              psi229 φ P + psi229d φ P = (29 : ℤ) • P) ∧
    (∀ P : G, psi229 φ (psi229 φ P) - (29 : ℤ) • psi229 φ P + (229 : ℤ) • P = 0) ∧
    (∀ P : G, (229 : ℤ) • P = 0 →
      let P1 := (79 : ℤ) • psi229d φ P
      let P2 := (79 : ℤ) • psi229 φ P
      P = P1 + P2 ∧ psi229 φ P1 = 0 ∧ psi229d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi229 φ Q1 = 0 → psi229d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi229 φ (P + Q) = psi229 φ P + psi229 φ Q := fun P Q => by
    unfold psi229; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi229d φ (P + Q) = psi229d φ P + psi229d φ Q := fun P Q => by
    unfold psi229d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi229 φ (k • P) = k • psi229 φ P := fun k P => by
    unfold psi229; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (17 : ℤ) k, mul_comm (5 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi229d φ (k • P) = k • psi229d φ P := fun k P => by
    unfold psi229d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (12 : ℤ) k, mul_comm (5 : ℤ) k]
  have hnorm1 : ∀ P : G, psi229d φ (psi229 φ P) = (229 : ℤ) • P := fun P => by
    unfold psi229d psi229
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h229 : (229 : ℤ) • P = (204 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h85 : (85 : ℤ) • φ P = (60 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h229, h85]; abel
  have hnorm2 : ∀ P : G, psi229 φ (psi229d φ P) = (229 : ℤ) • P := fun P => by
    unfold psi229 psi229d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h229 : (229 : ℤ) • P = (204 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h85 : (85 : ℤ) • φ P = (60 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h229, h85]; abel
  have htr : ∀ P : G, psi229 φ P + psi229d φ P = (29 : ℤ) • P := fun P => by
    unfold psi229 psi229d
    have h29 : (29 : ℤ) • P = (17 : ℤ) • P + (12 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h29]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi229 φ P)
    rw [hnorm1 P] at h1
    calc psi229 φ (psi229 φ P) - (29 : ℤ) • psi229 φ P + (229 : ℤ) • P
        = (psi229 φ (psi229 φ P) + (229 : ℤ) • P) - (29 : ℤ) • psi229 φ P := by abel
      _ = (29 : ℤ) • psi229 φ P - (29 : ℤ) • psi229 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h229
    dsimp only
    have hsum : (79 : ℤ) • psi229d φ P + (79 : ℤ) • psi229 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (79 * 29 : ℤ) = 1 + 10 * 229 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h229, zsmul_zero, add_zero]
    have hk1 : psi229 φ ((79 : ℤ) • psi229d φ P) = 0 := by rw [hsmul1, hnorm2 P, h229, zsmul_zero]
    have hk2 : psi229d φ ((79 : ℤ) • psi229 φ P) = 0 := by rw [hsmul2, hnorm1 P, h229, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_229 : (229 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi229d; simp [zsmul_zero]
    have hQ2_229 : (229 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi229; simp [zsmul_zero]
    have hd1 : psi229d φ P = (29 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi229 φ P = (29 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (79 * 29 : ℤ) = 1 + 10 * 229 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_229, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (79 * 29 : ℤ) = 1 + 10 * 229 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_229, zsmul_zero, add_zero]

end B57F_2
