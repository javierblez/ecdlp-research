import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B70F_2

def psi397 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (23 : ℤ) • P + (11 : ℤ) • φ P

def psi397d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (12 : ℤ) • P - (11 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 397` (`[23 + 11ω]` / `[12 - 11ω]`, `363*35 - 32*397 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[397] = ker(ψ397) ⊕ ker(ψ397d)` Splitting Theorem. -/
theorem j0_split_prime_397_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi397 φ P + psi397d φ P = (35 : ℤ) • P) ∧
    (∀ P : G, psi397d φ (psi397 φ P) = (397 : ℤ) • P ∧ psi397 φ (psi397d φ P) = (397 : ℤ) • P) ∧
    (∀ P : G, psi397 φ (psi397 φ P) - (35 : ℤ) • psi397 φ P + (397 : ℤ) • P = 0) ∧
    (∀ P : G, psi397 φ P = 0 → (397 : ℤ) • P = 0) ∧
    (∀ P : G, psi397d φ P = 0 → (397 : ℤ) • P = 0) ∧
    (∀ P : G, psi397 φ P = 0 → psi397d φ P = 0 → P = 0) ∧
    (∀ P : G, (397 : ℤ) • P = 0 →
      P = (363 : ℤ) • psi397d φ P + (363 : ℤ) • psi397 φ P ∧
      psi397 φ ((363 : ℤ) • psi397d φ P) = 0 ∧
      psi397d φ ((363 : ℤ) • psi397 φ P) = 0 ∧
      (11 : ℤ) • φ ((363 : ℤ) • psi397d φ P) = (-23 : ℤ) • ((363 : ℤ) • psi397d φ P) ∧
      (11 : ℤ) • φ ((363 : ℤ) • psi397 φ P) = (12 : ℤ) • ((363 : ℤ) • psi397 φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi397 φ P + psi397d φ P = (35 : ℤ) • P := fun P => by
    unfold psi397 psi397d
    have h35 : (35 : ℤ) • P = (23 : ℤ) • P + (12 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h35]; abel
  have hnorm1 : ∀ P : G, psi397d φ (psi397 φ P) = (397 : ℤ) • P := fun P => by
    unfold psi397d psi397
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h397 : (397 : ℤ) • P = (276 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h253 : (253 : ℤ) • φ P = (132 : ℤ) • φ P + (121 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h397, h253]; abel
  have hnorm2 : ∀ P : G, psi397 φ (psi397d φ P) = (397 : ℤ) • P := fun P => by
    unfold psi397 psi397d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h397 : (397 : ℤ) • P = (276 : ℤ) • P + (121 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h253 : (253 : ℤ) • φ P = (132 : ℤ) • φ P + (121 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h397, h253]; abel
  have hch : ∀ P : G, psi397 φ (psi397 φ P) - (35 : ℤ) • psi397 φ P + (397 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi397 φ P)
    have h2 := hnorm1 P
    calc psi397 φ (psi397 φ P) - (35 : ℤ) • psi397 φ P + (397 : ℤ) • P
        = psi397 φ (psi397 φ P) - (psi397 φ (psi397 φ P) + psi397d φ (psi397 φ P)) + psi397d φ (psi397 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi397 φ P = 0 → (397 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi397d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi397d φ P = 0 → (397 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi397; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi397 φ P = 0 → psi397d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h397 : (397 : ℤ) • P = 0 := hinc1 P h1
    have h35 : (35 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (363 * 35 + (-32) * 397 : ℤ) • P := by norm_num
      _ = (363 : ℤ) • ((35 : ℤ) • P) + (-32 : ℤ) • ((397 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h35, h397, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h397
  have hdecomp : P = (363 : ℤ) • psi397d φ P + (363 : ℤ) • psi397 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (363 * 35 : ℤ) = 1 + 32 * 397 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h397, zsmul_zero, add_zero]
  have hk1 : psi397 φ ((363 : ℤ) • psi397d φ P) = 0 := by
    unfold psi397
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (23 : ℤ) 363, mul_comm (11 : ℤ) 363,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (23 : ℤ) • psi397d φ P + (11 : ℤ) • φ (psi397d φ P) = psi397 φ (psi397d φ P) := rfl
    rw [this, hnorm2 P, h397, zsmul_zero]
  have hk2 : psi397d φ ((363 : ℤ) • psi397 φ P) = 0 := by
    unfold psi397d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (12 : ℤ) 363, mul_comm (11 : ℤ) 363,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (12 : ℤ) • psi397 φ P - (11 : ℤ) • φ (psi397 φ P) = psi397d φ (psi397 φ P) := rfl
    rw [this, hnorm1 P, h397, zsmul_zero]
  have he1 : (11 : ℤ) • φ ((363 : ℤ) • psi397d φ P) = (-23 : ℤ) • ((363 : ℤ) • psi397d φ P) := by
    unfold psi397 at hk1
    calc (11 : ℤ) • φ ((363 : ℤ) • psi397d φ P)
        = ((23 : ℤ) • ((363 : ℤ) • psi397d φ P) + (11 : ℤ) • φ ((363 : ℤ) • psi397d φ P)) -
          (23 : ℤ) • ((363 : ℤ) • psi397d φ P) := by abel
      _ = 0 - (23 : ℤ) • ((363 : ℤ) • psi397d φ P) := by rw [hk1]
      _ = (-23 : ℤ) • ((363 : ℤ) • psi397d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (11 : ℤ) • φ ((363 : ℤ) • psi397 φ P) = (12 : ℤ) • ((363 : ℤ) • psi397 φ P) := by
    unfold psi397d at hk2
    calc (11 : ℤ) • φ ((363 : ℤ) • psi397 φ P)
        = (12 : ℤ) • ((363 : ℤ) • psi397 φ P) -
          ((12 : ℤ) • ((363 : ℤ) • psi397 φ P) - (11 : ℤ) • φ ((363 : ℤ) • psi397 φ P)) := by abel
      _ = (12 : ℤ) • ((363 : ℤ) • psi397 φ P) - 0 := by rw [hk2]
      _ = (12 : ℤ) • ((363 : ℤ) • psi397 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B70F_2
