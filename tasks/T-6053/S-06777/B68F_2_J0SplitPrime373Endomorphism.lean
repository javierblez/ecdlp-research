import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B68F_2

def psi373 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (21 : ℤ) • P + (4 : ℤ) • φ P

def psi373d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (17 : ℤ) • P - (4 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 373` (`[21 + 4ω]` / `[17 - 4ω]`, `108*38 - 11*373 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[373] = ker(ψ373) ⊕ ker(ψ373d)` Splitting Theorem. -/
theorem j0_split_prime_373_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi373 φ P + psi373d φ P = (38 : ℤ) • P) ∧
    (∀ P : G, psi373d φ (psi373 φ P) = (373 : ℤ) • P ∧ psi373 φ (psi373d φ P) = (373 : ℤ) • P) ∧
    (∀ P : G, psi373 φ (psi373 φ P) - (38 : ℤ) • psi373 φ P + (373 : ℤ) • P = 0) ∧
    (∀ P : G, psi373 φ P = 0 → (373 : ℤ) • P = 0) ∧
    (∀ P : G, psi373d φ P = 0 → (373 : ℤ) • P = 0) ∧
    (∀ P : G, psi373 φ P = 0 → psi373d φ P = 0 → P = 0) ∧
    (∀ P : G, (373 : ℤ) • P = 0 →
      P = (108 : ℤ) • psi373d φ P + (108 : ℤ) • psi373 φ P ∧
      psi373 φ ((108 : ℤ) • psi373d φ P) = 0 ∧
      psi373d φ ((108 : ℤ) • psi373 φ P) = 0 ∧
      (4 : ℤ) • φ ((108 : ℤ) • psi373d φ P) = (-21 : ℤ) • ((108 : ℤ) • psi373d φ P) ∧
      (4 : ℤ) • φ ((108 : ℤ) • psi373 φ P) = (17 : ℤ) • ((108 : ℤ) • psi373 φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi373 φ P + psi373d φ P = (38 : ℤ) • P := fun P => by
    unfold psi373 psi373d
    have h38 : (38 : ℤ) • P = (21 : ℤ) • P + (17 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h38]; abel
  have hnorm1 : ∀ P : G, psi373d φ (psi373 φ P) = (373 : ℤ) • P := fun P => by
    unfold psi373d psi373
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h373 : (373 : ℤ) • P = (357 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h84 : (84 : ℤ) • φ P = (68 : ℤ) • φ P + (16 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h373, h84]; abel
  have hnorm2 : ∀ P : G, psi373 φ (psi373d φ P) = (373 : ℤ) • P := fun P => by
    unfold psi373 psi373d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h373 : (373 : ℤ) • P = (357 : ℤ) • P + (16 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h84 : (84 : ℤ) • φ P = (68 : ℤ) • φ P + (16 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h373, h84]; abel
  have hch : ∀ P : G, psi373 φ (psi373 φ P) - (38 : ℤ) • psi373 φ P + (373 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi373 φ P)
    have h2 := hnorm1 P
    calc psi373 φ (psi373 φ P) - (38 : ℤ) • psi373 φ P + (373 : ℤ) • P
        = psi373 φ (psi373 φ P) - (psi373 φ (psi373 φ P) + psi373d φ (psi373 φ P)) + psi373d φ (psi373 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi373 φ P = 0 → (373 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi373d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi373d φ P = 0 → (373 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi373; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi373 φ P = 0 → psi373d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h373 : (373 : ℤ) • P = 0 := hinc1 P h1
    have h38 : (38 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (108 * 38 + (-11) * 373 : ℤ) • P := by norm_num
      _ = (108 : ℤ) • ((38 : ℤ) • P) + (-11 : ℤ) • ((373 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h38, h373, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h373
  have hdecomp : P = (108 : ℤ) • psi373d φ P + (108 : ℤ) • psi373 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (108 * 38 : ℤ) = 1 + 11 * 373 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h373, zsmul_zero, add_zero]
  have hk1 : psi373 φ ((108 : ℤ) • psi373d φ P) = 0 := by
    unfold psi373
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (21 : ℤ) 108, mul_comm (4 : ℤ) 108,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (21 : ℤ) • psi373d φ P + (4 : ℤ) • φ (psi373d φ P) = psi373 φ (psi373d φ P) := rfl
    rw [this, hnorm2 P, h373, zsmul_zero]
  have hk2 : psi373d φ ((108 : ℤ) • psi373 φ P) = 0 := by
    unfold psi373d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (17 : ℤ) 108, mul_comm (4 : ℤ) 108,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (17 : ℤ) • psi373 φ P - (4 : ℤ) • φ (psi373 φ P) = psi373d φ (psi373 φ P) := rfl
    rw [this, hnorm1 P, h373, zsmul_zero]
  have he1 : (4 : ℤ) • φ ((108 : ℤ) • psi373d φ P) = (-21 : ℤ) • ((108 : ℤ) • psi373d φ P) := by
    unfold psi373 at hk1
    calc (4 : ℤ) • φ ((108 : ℤ) • psi373d φ P)
        = ((21 : ℤ) • ((108 : ℤ) • psi373d φ P) + (4 : ℤ) • φ ((108 : ℤ) • psi373d φ P)) -
          (21 : ℤ) • ((108 : ℤ) • psi373d φ P) := by abel
      _ = 0 - (21 : ℤ) • ((108 : ℤ) • psi373d φ P) := by rw [hk1]
      _ = (-21 : ℤ) • ((108 : ℤ) • psi373d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (4 : ℤ) • φ ((108 : ℤ) • psi373 φ P) = (17 : ℤ) • ((108 : ℤ) • psi373 φ P) := by
    unfold psi373d at hk2
    calc (4 : ℤ) • φ ((108 : ℤ) • psi373 φ P)
        = (17 : ℤ) • ((108 : ℤ) • psi373 φ P) -
          ((17 : ℤ) • ((108 : ℤ) • psi373 φ P) - (4 : ℤ) • φ ((108 : ℤ) • psi373 φ P)) := by abel
      _ = (17 : ℤ) • ((108 : ℤ) • psi373 φ P) - 0 := by rw [hk2]
      _ = (17 : ℤ) • ((108 : ℤ) • psi373 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B68F_2
