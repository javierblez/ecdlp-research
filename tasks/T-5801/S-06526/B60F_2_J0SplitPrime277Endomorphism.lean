import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B60F_2

def psi277 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (7 : ℤ) • φ P

def psi277d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 277` CM Endomorphism `[19 + 7ω]`, Dual `[12 - 7ω]` & Canonical
    `E[277] = ker(ψ277) ⊕ ker(ψ277d)` Direct-Sum Splitting Theorem (`143*31 - 16*277 = 1`). -/
theorem j0_split_prime_277_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi277d φ (psi277 φ P) = (277 : ℤ) • P ∧
              psi277 φ (psi277d φ P) = (277 : ℤ) • P ∧
              psi277 φ P + psi277d φ P = (31 : ℤ) • P) ∧
    (∀ P : G, psi277 φ (psi277 φ P) - (31 : ℤ) • psi277 φ P + (277 : ℤ) • P = 0) ∧
    (∀ P : G, (277 : ℤ) • P = 0 →
      let P1 := (143 : ℤ) • psi277d φ P
      let P2 := (143 : ℤ) • psi277 φ P
      P = P1 + P2 ∧ psi277 φ P1 = 0 ∧ psi277d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi277 φ Q1 = 0 → psi277d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi277 φ (P + Q) = psi277 φ P + psi277 φ Q := fun P Q => by
    unfold psi277; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi277d φ (P + Q) = psi277d φ P + psi277d φ Q := fun P Q => by
    unfold psi277d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi277 φ (k • P) = k • psi277 φ P := fun k P => by
    unfold psi277; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (19 : ℤ) k, mul_comm (7 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi277d φ (k • P) = k • psi277d φ P := fun k P => by
    unfold psi277d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                        mul_comm (12 : ℤ) k, mul_comm (7 : ℤ) k]
  have hnorm1 : ∀ P : G, psi277d φ (psi277 φ P) = (277 : ℤ) • P := fun P => by
    unfold psi277d psi277
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h277 : (277 : ℤ) • P = (228 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h133 : (133 : ℤ) • φ P = (84 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h277, h133]; abel
  have hnorm2 : ∀ P : G, psi277 φ (psi277d φ P) = (277 : ℤ) • P := fun P => by
    unfold psi277 psi277d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h277 : (277 : ℤ) • P = (228 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h133 : (133 : ℤ) • φ P = (84 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h277, h133]; abel
  have htr : ∀ P : G, psi277 φ P + psi277d φ P = (31 : ℤ) • P := fun P => by
    unfold psi277 psi277d
    have h31 : (31 : ℤ) • P = (19 : ℤ) • P + (12 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h31]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi277 φ P)
    rw [hnorm1 P] at h1
    calc psi277 φ (psi277 φ P) - (31 : ℤ) • psi277 φ P + (277 : ℤ) • P
        = (psi277 φ (psi277 φ P) + (277 : ℤ) • P) - (31 : ℤ) • psi277 φ P := by abel
      _ = (31 : ℤ) • psi277 φ P - (31 : ℤ) • psi277 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h277
    dsimp only
    have hsum : (143 : ℤ) • psi277d φ P + (143 : ℤ) • psi277 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (143 * 31 : ℤ) = 1 + 16 * 277 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h277, zsmul_zero, add_zero]
    have hk1 : psi277 φ ((143 : ℤ) • psi277d φ P) = 0 := by rw [hsmul1, hnorm2 P, h277, zsmul_zero]
    have hk2 : psi277d φ ((143 : ℤ) • psi277 φ P) = 0 := by rw [hsmul2, hnorm1 P, h277, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_277 : (277 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi277d; simp [zsmul_zero]
    have hQ2_277 : (277 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi277; simp [zsmul_zero]
    have hd1 : psi277d φ P = (31 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi277 φ P = (31 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (143 * 31 : ℤ) = 1 + 16 * 277 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_277, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (143 * 31 : ℤ) = 1 + 16 * 277 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_277, zsmul_zero, add_zero]

end B60F_2
