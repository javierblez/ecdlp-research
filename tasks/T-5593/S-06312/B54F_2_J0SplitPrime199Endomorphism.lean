import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B54F_2

def psi199 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P + (2 : ℤ) • φ P

def psi199d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (2 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 199` CM Endomorphism `[15 + 2*ω]`, Dual `[13 - 2*ω]` & Canonical
    `E[199] = ker(ψ199) ⊕ ker(ψ199d)` Direct-Sum Splitting Theorem (`64*28 - 9*199 = 1`). -/
theorem j0_split_prime_199_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi199d φ (psi199 φ P) = (199 : ℤ) • P ∧
              psi199 φ (psi199d φ P) = (199 : ℤ) • P ∧
              psi199 φ P + psi199d φ P = (28 : ℤ) • P) ∧
    (∀ P : G, psi199 φ (psi199 φ P) - (28 : ℤ) • psi199 φ P + (199 : ℤ) • P = 0) ∧
    (∀ P : G, (199 : ℤ) • P = 0 →
      let P1 := (64 : ℤ) • psi199d φ P
      let P2 := (64 : ℤ) • psi199 φ P
      P = P1 + P2 ∧ psi199 φ P1 = 0 ∧ psi199d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi199 φ Q1 = 0 → psi199d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi199 φ (P + Q) = psi199 φ P + psi199 φ Q := fun P Q => by
    unfold psi199; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi199d φ (P + Q) = psi199d φ P + psi199d φ Q := fun P Q => by
    unfold psi199d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi199 φ (k • P) = k • psi199 φ P := fun k P => by
    unfold psi199; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (15 : ℤ) k, mul_comm (2 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi199d φ (k • P) = k • psi199d φ P := fun k P => by
    unfold psi199d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (13 : ℤ) k, mul_comm (2 : ℤ) k]
  have hnorm1 : ∀ P : G, psi199d φ (psi199 φ P) = (199 : ℤ) • P := fun P => by
    unfold psi199d psi199
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h199 : (199 : ℤ) • P = (195 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h30 : (30 : ℤ) • φ P = (26 : ℤ) • φ P + (4 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h199, h30]; abel
  have hnorm2 : ∀ P : G, psi199 φ (psi199d φ P) = (199 : ℤ) • P := fun P => by
    unfold psi199 psi199d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h199 : (199 : ℤ) • P = (195 : ℤ) • P + (4 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h30 : (30 : ℤ) • φ P = (26 : ℤ) • φ P + (4 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h199, h30]; abel
  have htr : ∀ P : G, psi199 φ P + psi199d φ P = (28 : ℤ) • P := fun P => by
    unfold psi199 psi199d
    have h28 : (28 : ℤ) • P = (15 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h28]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi199 φ P)
    rw [hnorm1 P] at h1
    calc psi199 φ (psi199 φ P) - (28 : ℤ) • psi199 φ P + (199 : ℤ) • P
        = (psi199 φ (psi199 φ P) + (199 : ℤ) • P) - (28 : ℤ) • psi199 φ P := by abel
      _ = (28 : ℤ) • psi199 φ P - (28 : ℤ) • psi199 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h199
    dsimp only
    have hsum : (64 : ℤ) • psi199d φ P + (64 : ℤ) • psi199 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (64 * 28 : ℤ) = 1 + 9 * 199 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h199, zsmul_zero, add_zero]
    have hk1 : psi199 φ ((64 : ℤ) • psi199d φ P) = 0 := by rw [hsmul1, hnorm2 P, h199, zsmul_zero]
    have hk2 : psi199d φ ((64 : ℤ) • psi199 φ P) = 0 := by rw [hsmul2, hnorm1 P, h199, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_199 : (199 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi199d; simp [zsmul_zero]
    have hQ2_199 : (199 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi199; simp [zsmul_zero]
    have hd1 : psi199d φ P = (28 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi199 φ P = (28 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (64 * 28 : ℤ) = 1 + 9 * 199 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_199, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (64 * 28 : ℤ) = 1 + 9 * 199 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_199, zsmul_zero, add_zero]

end B54F_2
