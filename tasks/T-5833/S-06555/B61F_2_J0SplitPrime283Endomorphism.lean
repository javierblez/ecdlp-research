import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B61F_2

def psi283 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (19 : ℤ) • P + (6 : ℤ) • φ P

def psi283d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (6 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 283` CM Endomorphism `[19 + 6ω]`, Dual `[13 - 6ω]` & Canonical
    `E[283] = ker(ψ283) ⊕ ker(ψ283d)` Direct-Sum Splitting Theorem (`115*32 - 13*283 = 1`). -/
theorem j0_split_prime_283_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi283d φ (psi283 φ P) = (283 : ℤ) • P ∧
              psi283 φ (psi283d φ P) = (283 : ℤ) • P ∧
              psi283 φ P + psi283d φ P = (32 : ℤ) • P) ∧
    (∀ P : G, psi283 φ (psi283 φ P) - (32 : ℤ) • psi283 φ P + (283 : ℤ) • P = 0) ∧
    (∀ P : G, (283 : ℤ) • P = 0 →
      let P1 := (115 : ℤ) • psi283d φ P
      let P2 := (115 : ℤ) • psi283 φ P
      P = P1 + P2 ∧ psi283 φ P1 = 0 ∧ psi283d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi283 φ Q1 = 0 → psi283d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi283 φ (P + Q) = psi283 φ P + psi283 φ Q := fun P Q => by
    unfold psi283; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi283d φ (P + Q) = psi283d φ P + psi283d φ Q := fun P Q => by
    unfold psi283d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi283 φ (k • P) = k • psi283 φ P := fun k P => by
    unfold psi283; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (19 : ℤ) k, mul_comm (6 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi283d φ (k • P) = k • psi283d φ P := fun k P => by
    unfold psi283d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                        mul_comm (13 : ℤ) k, mul_comm (6 : ℤ) k]
  have hnorm1 : ∀ P : G, psi283d φ (psi283 φ P) = (283 : ℤ) • P := fun P => by
    unfold psi283d psi283
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h283 : (283 : ℤ) • P = (247 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h114 : (114 : ℤ) • φ P = (78 : ℤ) • φ P + (36 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h283, h114]; abel
  have hnorm2 : ∀ P : G, psi283 φ (psi283d φ P) = (283 : ℤ) • P := fun P => by
    unfold psi283 psi283d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h283 : (283 : ℤ) • P = (247 : ℤ) • P + (36 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h114 : (114 : ℤ) • φ P = (78 : ℤ) • φ P + (36 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h283, h114]; abel
  have htr : ∀ P : G, psi283 φ P + psi283d φ P = (32 : ℤ) • P := fun P => by
    unfold psi283 psi283d
    have h32 : (32 : ℤ) • P = (19 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h32]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi283 φ P)
    rw [hnorm1 P] at h1
    calc psi283 φ (psi283 φ P) - (32 : ℤ) • psi283 φ P + (283 : ℤ) • P
        = (psi283 φ (psi283 φ P) + (283 : ℤ) • P) - (32 : ℤ) • psi283 φ P := by abel
      _ = (32 : ℤ) • psi283 φ P - (32 : ℤ) • psi283 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h283
    dsimp only
    have hsum : (115 : ℤ) • psi283d φ P + (115 : ℤ) • psi283 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (115 * 32 : ℤ) = 1 + 13 * 283 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h283, zsmul_zero, add_zero]
    have hk1 : psi283 φ ((115 : ℤ) • psi283d φ P) = 0 := by rw [hsmul1, hnorm2 P, h283, zsmul_zero]
    have hk2 : psi283d φ ((115 : ℤ) • psi283 φ P) = 0 := by rw [hsmul2, hnorm1 P, h283, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_283 : (283 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi283d; simp [zsmul_zero]
    have hQ2_283 : (283 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi283; simp [zsmul_zero]
    have hd1 : psi283d φ P = (32 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi283 φ P = (32 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (115 * 32 : ℤ) = 1 + 13 * 283 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_283, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (115 * 32 : ℤ) = 1 + 13 * 283 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_283, zsmul_zero, add_zero]

end B61F_2
