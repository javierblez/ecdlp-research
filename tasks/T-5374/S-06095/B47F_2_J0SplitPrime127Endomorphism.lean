import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B47F_2

def psi127 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + (6 : ℤ) • φ P

def psi127d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (7 : ℤ) • P - (6 : ℤ) • φ P

/-- `j = 0` Mersenne Split-Prime `l = 127 = 2^7 - 1` CM Endomorphism `[13 + 6*ω]`, Dual `[7 - 6*ω]` &
    Canonical `E[127] = ker(ψ127) ⊕ ker(ψ127d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_127_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi127d φ (psi127 φ P) = (127 : ℤ) • P ∧
              psi127 φ (psi127d φ P) = (127 : ℤ) • P ∧
              psi127 φ P + psi127d φ P = (20 : ℤ) • P) ∧
    (∀ P : G, psi127 φ (psi127 φ P) - (20 : ℤ) • psi127 φ P + (127 : ℤ) • P = 0) ∧
    (∀ P : G, (127 : ℤ) • P = 0 →
      let P1 := (108 : ℤ) • psi127d φ P
      let P2 := (108 : ℤ) • psi127 φ P
      P = P1 + P2 ∧ psi127 φ P1 = 0 ∧ psi127d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi127 φ Q1 = 0 → psi127d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi127 φ (P + Q) = psi127 φ P + psi127 φ Q := fun P Q => by
    unfold psi127; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi127d φ (P + Q) = psi127d φ P + psi127d φ Q := fun P Q => by
    unfold psi127d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi127 φ (k • P) = k • psi127 φ P := fun k P => by
    unfold psi127; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (13 : ℤ) k, mul_comm (6 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi127d φ (k • P) = k • psi127d φ P := fun k P => by
    unfold psi127d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (7 : ℤ) k, mul_comm (6 : ℤ) k]
  have hnorm1 : ∀ P : G, psi127d φ (psi127 φ P) = (127 : ℤ) • P := fun P => by
    unfold psi127d psi127
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h127 : (127 : ℤ) • P = (91 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h78 : (78 : ℤ) • φ P = (42 : ℤ) • φ P + (36 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h127, h78]; abel
  have hnorm2 : ∀ P : G, psi127 φ (psi127d φ P) = (127 : ℤ) • P := fun P => by
    unfold psi127 psi127d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h127 : (127 : ℤ) • P = (91 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h78 : (78 : ℤ) • φ P = (42 : ℤ) • φ P + (36 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h127, h78]; abel
  have htr : ∀ P : G, psi127 φ P + psi127d φ P = (20 : ℤ) • P := fun P => by
    unfold psi127 psi127d
    have h20 : (20 : ℤ) • P = (13 : ℤ) • P + (7 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h20]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi127 φ P)
    rw [hnorm1 P] at h1
    calc psi127 φ (psi127 φ P) - (20 : ℤ) • psi127 φ P + (127 : ℤ) • P
        = (psi127 φ (psi127 φ P) + (127 : ℤ) • P) - (20 : ℤ) • psi127 φ P := by abel
      _ = (20 : ℤ) • psi127 φ P - (20 : ℤ) • psi127 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h127
    dsimp only
    have hsum : (108 : ℤ) • psi127d φ P + (108 : ℤ) • psi127 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (108 * 20 : ℤ) = 1 + 17 * 127 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h127, zsmul_zero, add_zero]
    have hk1 : psi127 φ ((108 : ℤ) • psi127d φ P) = 0 := by
      rw [hsmul1, hnorm2 P, h127, zsmul_zero]
    have hk2 : psi127d φ ((108 : ℤ) • psi127 φ P) = 0 := by
      rw [hsmul2, hnorm1 P, h127, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_127 : (127 : ℤ) • Q1 = 0 := by
      rw [← hnorm1 Q1, hQ1]; unfold psi127d; simp [zsmul_zero]
    have hQ2_127 : (127 : ℤ) • Q2 = 0 := by
      rw [← hnorm2 Q2, hQ2]; unfold psi127; simp [zsmul_zero]
    have hd1 : psi127d φ P = (20 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi127 φ P = (20 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (108 * 20 : ℤ) = 1 + 17 * 127 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_127, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (108 * 20 : ℤ) = 1 + 17 * 127 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_127, zsmul_zero, add_zero]

end B47F_2
