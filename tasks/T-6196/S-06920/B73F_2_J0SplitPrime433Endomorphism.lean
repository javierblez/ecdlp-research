import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B73F_2

def psi433 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (24 : ℤ) • P + (11 : ℤ) • φ P

def psi433d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (11 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 433` (`[24 + 11ω]` / `[13 - 11ω]`, `316*37 - 27*433 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[433] = ker(ψ433) ⊕ ker(ψ433d)` Splitting Theorem. -/
theorem j0_split_prime_433_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi433 φ P + psi433d φ P = (37 : ℤ) • P) ∧
    (∀ P : G, psi433d φ (psi433 φ P) = (433 : ℤ) • P ∧ psi433 φ (psi433d φ P) = (433 : ℤ) • P) ∧
    (∀ P : G, psi433 φ (psi433 φ P) - (37 : ℤ) • psi433 φ P + (433 : ℤ) • P = 0) ∧
    (∀ P : G, psi433 φ P = 0 → (433 : ℤ) • P = 0) ∧
    (∀ P : G, psi433d φ P = 0 → (433 : ℤ) • P = 0) ∧
    (∀ P : G, psi433 φ P = 0 → psi433d φ P = 0 → P = 0) ∧
    (∀ P : G, (433 : ℤ) • P = 0 →
      P = (316 : ℤ) • psi433d φ P + (316 : ℤ) • psi433 φ P ∧
      psi433 φ ((316 : ℤ) • psi433d φ P) = 0 ∧
      psi433d φ ((316 : ℤ) • psi433 φ P) = 0 ∧
      (11 : ℤ) • φ ((316 : ℤ) • psi433d φ P) = (-24 : ℤ) • ((316 : ℤ) • psi433d φ P) ∧
      (11 : ℤ) • φ ((316 : ℤ) • psi433 φ P) = (13 : ℤ) • ((316 : ℤ) • psi433 φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi433 φ P + psi433d φ P = (37 : ℤ) • P := fun P => by
    unfold psi433 psi433d
    have htr_eq : (37 : ℤ) • P = (24 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi433d φ (psi433 φ P) = (433 : ℤ) • P := fun P => by
    unfold psi433d psi433
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (433 : ℤ) • P = (312 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (264 : ℤ) • φ P = (143 : ℤ) • φ P + (121 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi433 φ (psi433d φ P) = (433 : ℤ) • P := fun P => by
    unfold psi433 psi433d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (433 : ℤ) • P = (312 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (264 : ℤ) • φ P = (143 : ℤ) • φ P + (121 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi433 φ (psi433 φ P) - (37 : ℤ) • psi433 φ P + (433 : ℤ) • P = 0 := fun P => by
    have h1 : (37 : ℤ) • psi433 φ P = psi433 φ (psi433 φ P) + psi433d φ (psi433 φ P) := (htr (psi433 φ P)).symm
    have h2 : (433 : ℤ) • P = psi433d φ (psi433 φ P) := (hnorm1 P).symm
    calc psi433 φ (psi433 φ P) - (37 : ℤ) • psi433 φ P + (433 : ℤ) • P
        = psi433 φ (psi433 φ P) - (psi433 φ (psi433 φ P) + psi433d φ (psi433 φ P)) + psi433d φ (psi433 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi433 φ P = 0 → (433 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi433d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi433d φ P = 0 → (433 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi433; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi433 φ P = 0 → psi433d φ P = 0 → P = 0 := fun P h1 h2 => by
    have hl : (433 : ℤ) • P = 0 := hinc1 P h1
    have htr0 : (37 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (316 * 37 + (-27) * 433 : ℤ) • P := by norm_num
      _ = (316 : ℤ) • ((37 : ℤ) • P) + (-27 : ℤ) • ((433 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [htr0, hl, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P hl
  have hdecomp : P = (316 : ℤ) • psi433d φ P + (316 : ℤ) • psi433 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (316 * 37 : ℤ) = 1 + 27 * 433 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hl, zsmul_zero, add_zero]
  have hk1 : psi433 φ ((316 : ℤ) • psi433d φ P) = 0 := by
    unfold psi433
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (24 : ℤ) 316, mul_comm (11 : ℤ) 316,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (24 : ℤ) • psi433d φ P + (11 : ℤ) • φ (psi433d φ P) = psi433 φ (psi433d φ P) := rfl
    rw [this, hnorm2 P, hl, zsmul_zero]
  have hk2 : psi433d φ ((316 : ℤ) • psi433 φ P) = 0 := by
    unfold psi433d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 316, mul_comm (11 : ℤ) 316,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (13 : ℤ) • psi433 φ P - (11 : ℤ) • φ (psi433 φ P) = psi433d φ (psi433 φ P) := rfl
    rw [this, hnorm1 P, hl, zsmul_zero]
  have he1 : (11 : ℤ) • φ ((316 : ℤ) • psi433d φ P) = (-24 : ℤ) • ((316 : ℤ) • psi433d φ P) := by
    unfold psi433 at hk1
    calc (11 : ℤ) • φ ((316 : ℤ) • psi433d φ P)
        = ((24 : ℤ) • ((316 : ℤ) • psi433d φ P) + (11 : ℤ) • φ ((316 : ℤ) • psi433d φ P)) -
          (24 : ℤ) • ((316 : ℤ) • psi433d φ P) := by abel
      _ = 0 - (24 : ℤ) • ((316 : ℤ) • psi433d φ P) := by rw [hk1]
      _ = (-24 : ℤ) • ((316 : ℤ) • psi433d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (11 : ℤ) • φ ((316 : ℤ) • psi433 φ P) = (13 : ℤ) • ((316 : ℤ) • psi433 φ P) := by
    unfold psi433d at hk2
    calc (11 : ℤ) • φ ((316 : ℤ) • psi433 φ P)
        = (13 : ℤ) • ((316 : ℤ) • psi433 φ P) -
          ((13 : ℤ) • ((316 : ℤ) • psi433 φ P) - (11 : ℤ) • φ ((316 : ℤ) • psi433 φ P)) := by abel
      _ = (13 : ℤ) • ((316 : ℤ) • psi433 φ P) - 0 := by rw [hk2]
      _ = (13 : ℤ) • ((316 : ℤ) • psi433 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B73F_2
