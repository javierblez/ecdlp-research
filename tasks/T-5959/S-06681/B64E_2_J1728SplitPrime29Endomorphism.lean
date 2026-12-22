import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B64E_2

def psi29 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (5 : ℤ) • P + (2 : ℤ) • φ P

def psi29d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (5 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 29` CM Endomorphism `[5 + 2i]`, Dual `[5 - 2i]` & Canonical
    `E[29] = ker(ψ29) ⊕ ker(ψ29d)` Direct-Sum Splitting Theorem (`3*10 - 29 = 1`). -/
theorem j1728_split_prime_29_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi29d φ (psi29 φ P) = (29 : ℤ) • P ∧
              psi29 φ (psi29d φ P) = (29 : ℤ) • P ∧
              psi29 φ P + psi29d φ P = (10 : ℤ) • P) ∧
    (∀ P : G, psi29 φ (psi29 φ P) - (10 : ℤ) • psi29 φ P + (29 : ℤ) • P = 0) ∧
    (∀ P : G, (29 : ℤ) • P = 0 →
      let P1 := (3 : ℤ) • psi29d φ P
      let P2 := (3 : ℤ) • psi29 φ P
      P = P1 + P2 ∧ psi29 φ P1 = 0 ∧ psi29d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi29 φ Q1 = 0 → psi29d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hadd1 : ∀ P Q : G, psi29 φ (P + Q) = psi29 φ P + psi29 φ Q := fun P Q => by
    unfold psi29; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi29d φ (P + Q) = psi29d φ P + psi29d φ Q := fun P Q => by
    unfold psi29d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi29 φ (k • P) = k • psi29 φ P := fun k P => by
    unfold psi29; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (5 : ℤ) k, mul_comm (2 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi29d φ (k • P) = k • psi29d φ P := fun k P => by
    unfold psi29d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (5 : ℤ) k, mul_comm (2 : ℤ) k]
  have hnorm1 : ∀ P : G, psi29d φ (psi29 φ P) = (29 : ℤ) • P := fun P => by
    unfold psi29d psi29
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h29 : (29 : ℤ) • P = (25 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h29]; abel
  have hnorm2 : ∀ P : G, psi29 φ (psi29d φ P) = (29 : ℤ) • P := fun P => by
    unfold psi29 psi29d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h29 : (29 : ℤ) • P = (25 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h29]; abel
  have htr : ∀ P : G, psi29 φ P + psi29d φ P = (10 : ℤ) • P := fun P => by
    unfold psi29 psi29d
    have h10 : (10 : ℤ) • P = (5 : ℤ) • P + (5 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h10]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi29 φ P)
    rw [hnorm1 P] at h1
    calc psi29 φ (psi29 φ P) - (10 : ℤ) • psi29 φ P + (29 : ℤ) • P
        = (psi29 φ (psi29 φ P) + (29 : ℤ) • P) - (10 : ℤ) • psi29 φ P := by abel
      _ = (10 : ℤ) • psi29 φ P - (10 : ℤ) • psi29 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h29
    dsimp only
    have hsum : (3 : ℤ) • psi29d φ P + (3 : ℤ) • psi29 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (3 * 10 : ℤ) = 1 + 1 * 29 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h29, zsmul_zero, add_zero]
    have hk1 : psi29 φ ((3 : ℤ) • psi29d φ P) = 0 := by rw [hsmul1, hnorm2 P, h29, zsmul_zero]
    have hk2 : psi29d φ ((3 : ℤ) • psi29 φ P) = 0 := by rw [hsmul2, hnorm1 P, h29, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_29 : (29 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi29d; simp [zsmul_zero]
    have hQ2_29 : (29 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi29; simp [zsmul_zero]
    have hd1 : psi29d φ P = (10 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi29 φ P = (10 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (3 * 10 : ℤ) = 1 + 1 * 29 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_29, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (3 * 10 : ℤ) = 1 + 1 * 29 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_29, zsmul_zero, add_zero]

end B64E_2
