import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B65F_2

def psi337 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (21 : ℤ) • P + (8 : ℤ) • φ P

def psi337d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (8 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 337` CM Endomorphism `[21 + 8ω]`, Dual `[13 - 8ω]` & Canonical
    `E[337] = ker(ψ337) ⊕ ker(ψ337d)` Direct-Sum Splitting Theorem (`228*34 - 23*337 = 1`). -/
theorem j0_split_prime_337_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi337d φ (psi337 φ P) = (337 : ℤ) • P ∧
              psi337 φ (psi337d φ P) = (337 : ℤ) • P ∧
              psi337 φ P + psi337d φ P = (34 : ℤ) • P) ∧
    (∀ P : G, psi337 φ (psi337 φ P) - (34 : ℤ) • psi337 φ P + (337 : ℤ) • P = 0) ∧
    (∀ P : G, (337 : ℤ) • P = 0 →
      let P1 := (228 : ℤ) • psi337d φ P
      let P2 := (228 : ℤ) • psi337 φ P
      P = P1 + P2 ∧ psi337 φ P1 = 0 ∧ psi337d φ P2 = 0 ∧
      (∀ Q1 Q2 : G, P = Q1 + Q2 → psi337 φ Q1 = 0 → psi337d φ Q2 = 0 → Q1 = P1 ∧ Q2 = P2)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have hadd1 : ∀ P Q : G, psi337 φ (P + Q) = psi337 φ P + psi337 φ Q := fun P Q => by
    unfold psi337; rw [map_add, zsmul_add, zsmul_add]; abel
  have hadd2 : ∀ P Q : G, psi337d φ (P + Q) = psi337d φ P + psi337d φ Q := fun P Q => by
    unfold psi337d; rw [map_add, zsmul_add, zsmul_add]; abel
  have hsmul1 : ∀ (k : ℤ) (P : G), psi337 φ (k • P) = k • psi337 φ P := fun k P => by
    unfold psi337; rw [map_zsmul, zsmul_add, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                      mul_comm (21 : ℤ) k, mul_comm (8 : ℤ) k]
  have hsmul2 : ∀ (k : ℤ) (P : G), psi337d φ (k • P) = k • psi337d φ P := fun k P => by
    unfold psi337d; rw [map_zsmul, zsmul_sub, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul, ← mul_zsmul,
                       mul_comm (13 : ℤ) k, mul_comm (8 : ℤ) k]
  have hnorm1 : ∀ P : G, psi337d φ (psi337 φ P) = (337 : ℤ) • P := fun P => by
    unfold psi337d psi337
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h337 : (337 : ℤ) • P = (273 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h168 : (168 : ℤ) • φ P = (104 : ℤ) • φ P + (64 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h337, h168]; abel
  have hnorm2 : ∀ P : G, psi337 φ (psi337d φ P) = (337 : ℤ) • P := fun P => by
    unfold psi337 psi337d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h337 : (337 : ℤ) • P = (273 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h168 : (168 : ℤ) • φ P = (104 : ℤ) • φ P + (64 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h337, h168]; abel
  have htr : ∀ P : G, psi337 φ P + psi337d φ P = (34 : ℤ) • P := fun P => by
    unfold psi337 psi337d
    have h34 : (34 : ℤ) • P = (21 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h34]; abel
  refine ⟨fun P => ⟨hnorm1 P, hnorm2 P, htr P⟩, ?_, ?_⟩
  · intro P
    have h1 := htr (psi337 φ P)
    rw [hnorm1 P] at h1
    calc psi337 φ (psi337 φ P) - (34 : ℤ) • psi337 φ P + (337 : ℤ) • P
        = (psi337 φ (psi337 φ P) + (337 : ℤ) • P) - (34 : ℤ) • psi337 φ P := by abel
      _ = (34 : ℤ) • psi337 φ P - (34 : ℤ) • psi337 φ P := by rw [h1]
      _ = 0 := sub_self _
  · intro P h337
    dsimp only
    have hsum : (228 : ℤ) • psi337d φ P + (228 : ℤ) • psi337 φ P = P := by
      rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
      have hbez : (228 * 34 : ℤ) = 1 + 23 * 337 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h337, zsmul_zero, add_zero]
    have hk1 : psi337 φ ((228 : ℤ) • psi337d φ P) = 0 := by rw [hsmul1, hnorm2 P, h337, zsmul_zero]
    have hk2 : psi337d φ ((228 : ℤ) • psi337 φ P) = 0 := by rw [hsmul2, hnorm1 P, h337, zsmul_zero]
    refine ⟨hsum.symm, hk1, hk2, ?_⟩
    intro Q1 Q2 hPQ hQ1 hQ2
    have hQ1_337 : (337 : ℤ) • Q1 = 0 := by rw [← hnorm1 Q1, hQ1]; unfold psi337d; simp [zsmul_zero]
    have hQ2_337 : (337 : ℤ) • Q2 = 0 := by rw [← hnorm2 Q2, hQ2]; unfold psi337; simp [zsmul_zero]
    have hd1 : psi337d φ P = (34 : ℤ) • Q1 := by
      rw [hPQ, hadd2, hQ2, add_zero]
      have := htr Q1; rw [hQ1, zero_add] at this; exact this
    have hd2 : psi337 φ P = (34 : ℤ) • Q2 := by
      rw [hPQ, hadd1, hQ1, zero_add]
      have := htr Q2; rw [hQ2, add_zero] at this; exact this
    constructor
    · rw [hd1, ← mul_zsmul]
      have hbez : (228 * 34 : ℤ) = 1 + 23 * 337 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ1_337, zsmul_zero, add_zero]
    · rw [hd2, ← mul_zsmul]
      have hbez : (228 * 34 : ℤ) = 1 + 23 * 337 := by norm_num
      rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hQ2_337, zsmul_zero, add_zero]

end B65F_2
