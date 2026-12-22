import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B48F_2

def psi139 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P + (3 : ℤ) • φ P

def psi139d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 139` CM Endomorphism `[13 + 3*ω]`, Dual `[10 - 3*ω]` & Canonical
    `E[139] = ker(ψ139) ⊕ ker(ψ139d)` Direct-Sum Splitting Theorem. -/
theorem j0_split_prime_139_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi139d φ (psi139 φ P) = (139 : ℤ) • P ∧
              psi139 φ (psi139d φ P) = (139 : ℤ) • P ∧
              psi139 φ P + psi139d φ P = (23 : ℤ) • P) ∧
    (∀ P : G, psi139 φ (psi139 φ P) - (23 : ℤ) • psi139 φ P + (139 : ℤ) • P = 0) ∧
    (∀ P : G, (139 : ℤ) • P = 0 →
      let P1 := (133 : ℤ) • psi139d φ P
      let P2 := (133 : ℤ) • psi139 φ P
      P = P1 + P2 ∧ psi139 φ P1 = 0 ∧ psi139d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi139 φ Q1 = 0 → psi139d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi139 φ (P + Q) = psi139 φ P + psi139 φ Q := fun P Q => by
    unfold psi139; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi139d φ (P + Q) = psi139d φ P + psi139d φ Q := fun P Q => by
    unfold psi139d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi139 φ (k • P) = k • psi139 φ P := fun k P => by
    unfold psi139; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (13 : ℤ) k, mul_comm (3 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi139d φ (k • P) = k • psi139d φ P := fun k P => by
    unfold psi139d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul]
    rw [mul_comm (10 : ℤ) k, mul_comm (3 : ℤ) k]
  have hnorm1 : ∀ P : G, psi139d φ (psi139 φ P) = (139 : ℤ) • P := fun P => by
    unfold psi139d psi139
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h139 : (139 : ℤ) • P = (130 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h39 : (39 : ℤ) • φ P = (30 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h139, h39]; abel
  have hnorm2 : ∀ P : G, psi139 φ (psi139d φ P) = (139 : ℤ) • P := fun P => by
    unfold psi139 psi139d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h139 : (139 : ℤ) • P = (130 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h39 : (39 : ℤ) • φ P = (30 : ℤ) • φ P + (9 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h139, h39]; abel
  have htr : ∀ P : G, psi139 φ P + psi139d φ P = (23 : ℤ) • P := fun P => by
    unfold psi139 psi139d
    have h23 : (23 : ℤ) • P = (13 : ℤ) • P + (10 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h23]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi139 φ P)
    rw [hnorm1 P] at h1
    calc psi139 φ (psi139 φ P) - (23 : ℤ) • psi139 φ P + (139 : ℤ) • P
        = (psi139 φ (psi139 φ P) + (139 : ℤ) • P) - (23 : ℤ) • psi139 φ P := by abel
      _ = (23 : ℤ) • psi139 φ P - (23 : ℤ) • psi139 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h139
    dsimp only
    have hsum : (133 : ℤ) • psi139d φ P + (133 : ℤ) • psi139 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (133 * 23 : ℤ) = 1 + 22 * 139 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h139, zsmul_zero, add_zero]
    have hk1 : psi139 φ ((133 : ℤ) • psi139d φ P) = 0 := by rw [hsmul1, hnorm2 P, h139, zsmul_zero]
    have hk2 : psi139d φ ((133 : ℤ) • psi139 φ P) = 0 := by rw [hsmul2, hnorm1 P, h139, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_139 : (139 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi139d; simp [zsmul_zero]
    have hQ2_139 : (139 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi139; simp [zsmul_zero]
    have hd1 : psi139d φ P = (23 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi139 φ P = (23 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (133 * 23 : ℤ) = 1 + 22 * 139 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_139, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (133 * 23 : ℤ) = 1 + 22 * 139 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_139, zsmul_zero, add_zero]

end B48F_2
