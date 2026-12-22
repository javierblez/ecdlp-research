import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B58F_2

def psi241 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (16 : ℤ) • P + φ P

def psi241d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P - φ P

/-- `j = 0` Split-Prime `l = 241` CM Endomorphism `[16 + ω]`, Dual `[15 - ω]` & Canonical
    `E[241] = ker(ψ241) ⊕ ker(ψ241d)` Direct-Sum Splitting Theorem (`70*31 - 9*241 = 1`). -/
theorem j0_split_prime_241_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi241d φ (psi241 φ P) = (241 : ℤ) • P ∧
              psi241 φ (psi241d φ P) = (241 : ℤ) • P ∧
              psi241 φ P + psi241d φ P = (31 : ℤ) • P) ∧
    (∀ P : G, psi241 φ (psi241 φ P) - (31 : ℤ) • psi241 φ P + (241 : ℤ) • P = 0) ∧
    (∀ P : G, (241 : ℤ) • P = 0 →
      let P1 := (70 : ℤ) • psi241d φ P
      let P2 := (70 : ℤ) • psi241 φ P
      P = P1 + P2 ∧ psi241 φ P1 = 0 ∧ psi241d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi241 φ Q1 = 0 → psi241d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi241 φ (P + Q) = psi241 φ P + psi241 φ Q := fun P Q => by
    unfold psi241; rw [map_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi241d φ (P + Q) = psi241d φ P + psi241d φ Q := fun P Q => by
    unfold psi241d; rw [map_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi241 φ (k • P) = k • psi241 φ P := fun k P => by
    unfold psi241; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, mul_comm (16 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi241d φ (k • P) = k • psi241d φ P := fun k P => by
    unfold psi241d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) k]
  have hnorm1 : ∀ P : G, psi241d φ (psi241 φ P) = (241 : ℤ) • P := fun P => by
    unfold psi241d psi241
    rw [map_add, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h241 : (241 : ℤ) • P = (240 : ℤ) • P + P := by
      calc (241 : ℤ) • P = (240 + 1 : ℤ) • P := by norm_num
        _ = (240 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h16 : (16 : ℤ) • φ P = (15 : ℤ) • φ P + φ P := by
      calc (16 : ℤ) • φ P = (15 + 1 : ℤ) • φ P := by norm_num
        _ = (15 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h241, h16]; abel
  have hnorm2 : ∀ P : G, psi241 φ (psi241d φ P) = (241 : ℤ) • P := fun P => by
    unfold psi241 psi241d
    rw [map_sub, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h241 : (241 : ℤ) • P = (240 : ℤ) • P + P := by
      calc (241 : ℤ) • P = (240 + 1 : ℤ) • P := by norm_num
        _ = (240 : ℤ) • P + P := by rw [add_zsmul, one_zsmul]
    have h16 : (16 : ℤ) • φ P = (15 : ℤ) • φ P + φ P := by
      calc (16 : ℤ) • φ P = (15 + 1 : ℤ) • φ P := by norm_num
        _ = (15 : ℤ) • φ P + φ P := by rw [add_zsmul, one_zsmul]
    norm_num; rw [h241, h16]; abel
  have htr : ∀ P : G, psi241 φ P + psi241d φ P = (31 : ℤ) • P := fun P => by
    unfold psi241 psi241d
    have h31 : (31 : ℤ) • P = (16 : ℤ) • P + (15 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h31]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi241 φ P)
    rw [hnorm1 P] at h1
    calc psi241 φ (psi241 φ P) - (31 : ℤ) • psi241 φ P + (241 : ℤ) • P
        = (psi241 φ (psi241 φ P) + (241 : ℤ) • P) - (31 : ℤ) • psi241 φ P := by abel
      _ = (31 : ℤ) • psi241 φ P - (31 : ℤ) • psi241 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h241
    dsimp only
    have hsum : (70 : ℤ) • psi241d φ P + (70 : ℤ) • psi241 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (70 * 31 : ℤ) = 1 + 9 * 241 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h241, zsmul_zero, add_zero]
    have hk1 : psi241 φ ((70 : ℤ) • psi241d φ P) = 0 := by rw [hsmul1, hnorm2 P, h241, zsmul_zero]
    have hk2 : psi241d φ ((70 : ℤ) • psi241 φ P) = 0 := by rw [hsmul2, hnorm1 P, h241, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_241 : (241 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi241d; simp [zsmul_zero]
    have hQ2_241 : (241 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi241; simp [zsmul_zero]
    have hd1 : psi241d φ P = (31 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi241 φ P = (31 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (70 * 31 : ℤ) = 1 + 9 * 241 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_241, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (70 * 31 : ℤ) = 1 + 9 * 241 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_241, zsmul_zero, add_zero]

end B58F_2
