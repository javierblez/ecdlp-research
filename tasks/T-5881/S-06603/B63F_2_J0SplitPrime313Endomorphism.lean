import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B63F_2

def psi313 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (3 : ℤ) • φ P

def psi313d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 313` CM Endomorphism `[19 + 3ω]`, Dual `[16 - 3ω]` & Canonical
    `E[313] = ker(ψ313) ⊕ ker(ψ313d)` Direct-Sum Splitting Theorem (`161*35 - 18*313 = 1`). -/
theorem j0_split_prime_313_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi313d φ (psi313 φ P) = (313 : ℤ) • P ∧
              psi313 φ (psi313d φ P) = (313 : ℤ) • P ∧
              psi313 φ P + psi313d φ P = (35 : ℤ) • P) ∧
    (∀ P : G, psi313 φ (psi313 φ P) - (35 : ℤ) • psi313 φ P + (313 : ℤ) • P = 0) ∧
    (∀ P : G, (313 : ℤ) • P = 0 →
      let P1 := (161 : ℤ) • psi313d φ P
      let P2 := (161 : ℤ) • psi313 φ P
      P = P1 + P2 ∧ psi313 φ P1 = 0 ∧ psi313d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi313 φ Q1 = 0 → psi313d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi313 φ (P + Q) = psi313 φ P + psi313 φ Q := fun P Q => by
    unfold psi313; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi313d φ (P + Q) = psi313d φ P + psi313d φ Q := fun P Q => by
    unfold psi313d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi313 φ (k • P) = k • psi313 φ P := fun k P => by
    unfold psi313; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (19 : ℤ) k, mul_comm (3 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi313d φ (k • P) = k • psi313d φ P := fun k P => by
    unfold psi313d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (16 : ℤ) k, mul_comm (3 : ℤ) k]
  have hnorm1 : ∀ P : G, psi313d φ (psi313 φ P) = (313 : ℤ) • P := fun P => by
    unfold psi313d psi313
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h313 : (313 : ℤ) • P = (304 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h57 : (57 : ℤ) • φ P = (48 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h313, h57]; abel
  have hnorm2 : ∀ P : G, psi313 φ (psi313d φ P) = (313 : ℤ) • P := fun P => by
    unfold psi313 psi313d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h313 : (313 : ℤ) • P = (304 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h57 : (57 : ℤ) • φ P = (48 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h313, h57]; abel
  have htr : ∀ P : G, psi313 φ P + psi313d φ P = (35 : ℤ) • P := fun P => by
    unfold psi313 psi313d
    have h35 : (35 : ℤ) • P = (19 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h35]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi313 φ P)
    rw [hnorm1 P] at h1
    calc psi313 φ (psi313 φ P) - (35 : ℤ) • psi313 φ P + (313 : ℤ) • P
        = (psi313 φ (psi313 φ P) + (313 : ℤ) • P) - (35 : ℤ) • psi313 φ P := by abel
      _ = (35 : ℤ) • psi313 φ P - (35 : ℤ) • psi313 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h313
    dsimp only
    have hsum : (161 : ℤ) • psi313d φ P + (161 : ℤ) • psi313 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (161 * 35 : ℤ) = 1 + 18 * 313 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h313, zsmul_zero, add_zero]
    have hk1 : psi313 φ ((161 : ℤ) • psi313d φ P) = 0 := by rw [hsmul1, hnorm2 P, h313, zsmul_zero]
    have hk2 : psi313d φ ((161 : ℤ) • psi313 φ P) = 0 := by rw [hsmul2, hnorm1 P, h313, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_313 : (313 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi313d; simp [zsmul_zero]
    have hQ2_313 : (313 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi313; simp [zsmul_zero]
    have hd1 : psi313d φ P = (35 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi313 φ P = (35 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (161 * 35 : ℤ) = 1 + 18 * 313 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_313, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (161 * 35 : ℤ) = 1 + 18 * 313 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_313, zsmul_zero, add_zero]

end B63F_2
