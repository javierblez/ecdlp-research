import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B56F_2

def psi223 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P + (6 : ℤ) • φ P

def psi223d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (11 : ℤ) • P - (6 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 223` CM Endomorphism `[17 + 6ω]`, Dual `[11 - 6ω]` & Canonical
    `E[223] = ker(ψ223) ⊕ ker(ψ223d)` Direct-Sum Splitting Theorem (`8*28 - 223 = 1`). -/
theorem j0_split_prime_223_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi223d φ (psi223 φ P) = (223 : ℤ) • P ∧
              psi223 φ (psi223d φ P) = (223 : ℤ) • P ∧
              psi223 φ P + psi223d φ P = (28 : ℤ) • P) ∧
    (∀ P : G, psi223 φ (psi223 φ P) - (28 : ℤ) • psi223 φ P + (223 : ℤ) • P = 0) ∧
    (∀ P : G, (223 : ℤ) • P = 0 →
      let P1 := (8 : ℤ) • psi223d φ P
      let P2 := (8 : ℤ) • psi223 φ P
      P = P1 + P2 ∧ psi223 φ P1 = 0 ∧ psi223d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi223 φ Q1 = 0 → psi223d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi223 φ (P + Q) = psi223 φ P + psi223 φ Q := fun P Q => by
    unfold psi223; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi223d φ (P + Q) = psi223d φ P + psi223d φ Q := fun P Q => by
    unfold psi223d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi223 φ (k • P) = k • psi223 φ P := fun k P => by
    unfold psi223; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (17 : ℤ) k, mul_comm (6 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi223d φ (k • P) = k • psi223d φ P := fun k P => by
    unfold psi223d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (11 : ℤ) k, mul_comm (6 : ℤ) k]
  have hnorm1 : ∀ P : G, psi223d φ (psi223 φ P) = (223 : ℤ) • P := fun P => by
    unfold psi223d psi223
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h223 : (223 : ℤ) • P = (187 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h102 : (102 : ℤ) • φ P = (66 : ℤ) • φ P + (36 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h223, h102]; abel
  have hnorm2 : ∀ P : G, psi223 φ (psi223d φ P) = (223 : ℤ) • P := fun P => by
    unfold psi223 psi223d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h223 : (223 : ℤ) • P = (187 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h102 : (102 : ℤ) • φ P = (66 : ℤ) • φ P + (36 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h223, h102]; abel
  have htr : ∀ P : G, psi223 φ P + psi223d φ P = (28 : ℤ) • P := fun P => by
    unfold psi223 psi223d
    have h28 : (28 : ℤ) • P = (17 : ℤ) • P + (11 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h28]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi223 φ P)
    rw [hnorm1 P] at h1
    calc psi223 φ (psi223 φ P) - (28 : ℤ) • psi223 φ P + (223 : ℤ) • P
        = (psi223 φ (psi223 φ P) + (223 : ℤ) • P) - (28 : ℤ) • psi223 φ P := by abel
      _ = (28 : ℤ) • psi223 φ P - (28 : ℤ) • psi223 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h223
    dsimp only
    have hsum : (8 : ℤ) • psi223d φ P + (8 : ℤ) • psi223 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (8 * 28 : ℤ) = 1 + 1 * 223 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h223, zsmul_zero, add_zero]
    have hk1 : psi223 φ ((8 : ℤ) • psi223d φ P) = 0 := by rw [hsmul1, hnorm2 P, h223, zsmul_zero]
    have hk2 : psi223d φ ((8 : ℤ) • psi223 φ P) = 0 := by rw [hsmul2, hnorm1 P, h223, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_223 : (223 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi223d; simp [zsmul_zero]
    have hQ2_223 : (223 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi223; simp [zsmul_zero]
    have hd1 : psi223d φ P = (28 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi223 φ P = (28 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (8 * 28 : ℤ) = 1 + 1 * 223 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_223, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (8 * 28 : ℤ) = 1 + 1 * 223 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_223, zsmul_zero, add_zero]

end B56F_2
