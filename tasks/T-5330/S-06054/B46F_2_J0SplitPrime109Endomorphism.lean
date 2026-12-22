import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B46F_2

def psi109 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P + (5 : ℤ) • φ P

def psi109d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (7 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 109` CM Endomorphism `[12 + 5*ω]`, Dual `[7 - 5*ω]` & Canonical
    `E[109] = ker(ψ109) ⊕ ker(ψ109d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_109_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi109d φ (psi109 φ P) = (109 : ℤ) • P ∧
              psi109 φ (psi109d φ P) = (109 : ℤ) • P ∧
              psi109 φ P + psi109d φ P = (19 : ℤ) • P) ∧
    (∀ P : G, psi109 φ (psi109 φ P) - (19 : ℤ) • psi109 φ P + (109 : ℤ) • P = 0) ∧
    (∀ P : G, (109 : ℤ) • P = 0 →
      let P1 := (23 : ℤ) • psi109d φ P
      let P2 := (23 : ℤ) • psi109 φ P
      P = P1 + P2 ∧ psi109 φ P1 = 0 ∧ psi109d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi109 φ Q1 = 0 → psi109d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi109 φ (P + Q) = psi109 φ P + psi109 φ Q := fun P Q => by
    unfold psi109; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi109d φ (P + Q) = psi109d φ P + psi109d φ Q := fun P Q => by
    unfold psi109d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi109 φ (k • P) = k • psi109 φ P := fun k P => by
    unfold psi109; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (12 : ℤ) k, mul_comm (5 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi109d φ (k • P) = k • psi109d φ P := fun k P => by
    unfold psi109d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (7 : ℤ) k, mul_comm (5 : ℤ) k]
  have hnorm1 : ∀ P : G, psi109d φ (psi109 φ P) = (109 : ℤ) • P := fun P => by
    unfold psi109d psi109
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h109 : (109 : ℤ) • P = (84 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (35 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h109, h60]; abel
  have hnorm2 : ∀ P : G, psi109 φ (psi109d φ P) = (109 : ℤ) • P := fun P => by
    unfold psi109 psi109d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h109 : (109 : ℤ) • P = (84 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h60 : (60 : ℤ) • φ P = (35 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h109, h60]; abel
  have htr : ∀ P : G, psi109 φ P + psi109d φ P = (19 : ℤ) • P := fun P => by
    unfold psi109 psi109d
    have h19 : (19 : ℤ) • P = (12 : ℤ) • P + (7 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h19]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi109 φ P)
    rw [hnorm1 P] at h1
    calc psi109 φ (psi109 φ P) - (19 : ℤ) • psi109 φ P + (109 : ℤ) • P
        = (psi109 φ (psi109 φ P) + (109 : ℤ) • P) - (19 : ℤ) • psi109 φ P := by abel
      _ = (19 : ℤ) • psi109 φ P - (19 : ℤ) • psi109 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h109
    dsimp only
    have hsum : (23 : ℤ) • psi109d φ P + (23 : ℤ) • psi109 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (23 * 19 : ℤ) = 1 + 4 * 109 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h109, zsmul_zero, add_zero]
    have hk1 : psi109 φ ((23 : ℤ) • psi109d φ P) = 0 := by
      rw [hsmul1, hnorm2 P, h109, zsmul_zero]
    have hk2 : psi109d φ ((23 : ℤ) • psi109 φ P) = 0 := by
      rw [hsmul2, hnorm1 P, h109, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_109 : (109 : ℤ) • Q1 = 0 := by
      rw [← hnorm1 Q1, hQ1]; unfold psi109d; simp [zsmul_zero]
    have hQ2_109 : (109 : ℤ) • Q2 = 0 := by
      rw [← hnorm2 Q2, hQ2]; unfold psi109; simp [zsmul_zero]
    have hd1 : psi109d φ P = (19 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi109 φ P = (19 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (23 * 19 : ℤ) = 1 + 4 * 109 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_109, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (23 * 19 : ℤ) = 1 + 4 * 109 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_109, zsmul_zero, add_zero]

end B46F_2
