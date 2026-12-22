import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B73E_2

def psi109 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P + (3 : ℤ) • φ P

def psi109d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (10 : ℤ) • P - (3 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 109` (`[10 + 3i]` / `[10 - 3i]`, `60*20 - 11*109 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[109] = ker(ψ109) ⊕ ker(ψ109d)` Splitting Theorem. -/
theorem j1728_split_prime_109_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi109 φ P + psi109d φ P = (20 : ℤ) • P) ∧
    (∀ P : G, psi109d φ (psi109 φ P) = (109 : ℤ) • P ∧ psi109 φ (psi109d φ P) = (109 : ℤ) • P) ∧
    (∀ P : G, psi109 φ (psi109 φ P) - (20 : ℤ) • psi109 φ P + (109 : ℤ) • P = 0) ∧
    (∀ P : G, psi109 φ P = 0 → (109 : ℤ) • P = 0) ∧
    (∀ P : G, psi109d φ P = 0 → (109 : ℤ) • P = 0) ∧
    (∀ P : G, psi109 φ P = 0 → psi109d φ P = 0 → P = 0) ∧
    (∀ P : G, (109 : ℤ) • P = 0 →
      P = (60 : ℤ) • psi109d φ P + (60 : ℤ) • psi109 φ P ∧
      psi109 φ ((60 : ℤ) • psi109d φ P) = 0 ∧
      psi109d φ ((60 : ℤ) • psi109 φ P) = 0 ∧
      (3 : ℤ) • φ ((60 : ℤ) • psi109d φ P) = (-10 : ℤ) • ((60 : ℤ) • psi109d φ P) ∧
      (3 : ℤ) • φ ((60 : ℤ) • psi109 φ P) = (10 : ℤ) • ((60 : ℤ) • psi109 φ P)) := by
  have htr : ∀ P : G, psi109 φ P + psi109d φ P = (20 : ℤ) • P := fun P => by
    unfold psi109 psi109d
    have htr_eq : (20 : ℤ) • P = (10 : ℤ) • P + (10 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi109d φ (psi109 φ P) = (109 : ℤ) • P := fun P => by
    unfold psi109d psi109
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have hl_eq : (109 : ℤ) • P = (100 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hnorm2 : ∀ P : G, psi109 φ (psi109d φ P) = (109 : ℤ) • P := fun P => by
    unfold psi109 psi109d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (109 : ℤ) • P = (100 : ℤ) • P + (9 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq]; abel
  have hch : ∀ P : G, psi109 φ (psi109 φ P) - (20 : ℤ) • psi109 φ P + (109 : ℤ) • P = 0 := fun P => by
    have h1 : (20 : ℤ) • psi109 φ P = psi109 φ (psi109 φ P) + psi109d φ (psi109 φ P) := (htr (psi109 φ P)).symm
    have h2 : (109 : ℤ) • P = psi109d φ (psi109 φ P) := (hnorm1 P).symm
    calc psi109 φ (psi109 φ P) - (20 : ℤ) • psi109 φ P + (109 : ℤ) • P
        = psi109 φ (psi109 φ P) - (psi109 φ (psi109 φ P) + psi109d φ (psi109 φ P)) + psi109d φ (psi109 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi109 φ P = 0 → (109 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi109d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi109d φ P = 0 → (109 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi109; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi109 φ P = 0 → psi109d φ P = 0 → P = 0 := fun P h1 h2 => by
    have hl : (109 : ℤ) • P = 0 := hinc1 P h1
    have htr0 : (20 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (60 * 20 + (-11) * 109 : ℤ) • P := by norm_num
      _ = (60 : ℤ) • ((20 : ℤ) • P) + (-11 : ℤ) • ((109 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [htr0, hl, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P hl
  have hdecomp : P = (60 : ℤ) • psi109d φ P + (60 : ℤ) • psi109 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (60 * 20 : ℤ) = 1 + 11 * 109 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hl, zsmul_zero, add_zero]
  have hk1 : psi109 φ ((60 : ℤ) • psi109d φ P) = 0 := by
    unfold psi109
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 60, mul_comm (3 : ℤ) 60,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (10 : ℤ) • psi109d φ P + (3 : ℤ) • φ (psi109d φ P) = psi109 φ (psi109d φ P) := rfl
    rw [this, hnorm2 P, hl, zsmul_zero]
  have hk2 : psi109d φ ((60 : ℤ) • psi109 φ P) = 0 := by
    unfold psi109d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (10 : ℤ) 60, mul_comm (3 : ℤ) 60,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (10 : ℤ) • psi109 φ P - (3 : ℤ) • φ (psi109 φ P) = psi109d φ (psi109 φ P) := rfl
    rw [this, hnorm1 P, hl, zsmul_zero]
  have he1 : (3 : ℤ) • φ ((60 : ℤ) • psi109d φ P) = (-10 : ℤ) • ((60 : ℤ) • psi109d φ P) := by
    unfold psi109 at hk1
    calc (3 : ℤ) • φ ((60 : ℤ) • psi109d φ P)
        = ((10 : ℤ) • ((60 : ℤ) • psi109d φ P) + (3 : ℤ) • φ ((60 : ℤ) • psi109d φ P)) -
          (10 : ℤ) • ((60 : ℤ) • psi109d φ P) := by abel
      _ = 0 - (10 : ℤ) • ((60 : ℤ) • psi109d φ P) := by rw [hk1]
      _ = (-10 : ℤ) • ((60 : ℤ) • psi109d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (3 : ℤ) • φ ((60 : ℤ) • psi109 φ P) = (10 : ℤ) • ((60 : ℤ) • psi109 φ P) := by
    unfold psi109d at hk2
    calc (3 : ℤ) • φ ((60 : ℤ) • psi109 φ P)
        = (10 : ℤ) • ((60 : ℤ) • psi109 φ P) -
          ((10 : ℤ) • ((60 : ℤ) • psi109 φ P) - (3 : ℤ) • φ ((60 : ℤ) • psi109 φ P)) := by abel
      _ = (10 : ℤ) • ((60 : ℤ) • psi109 φ P) - 0 := by rw [hk2]
      _ = (10 : ℤ) • ((60 : ℤ) • psi109 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B73E_2
