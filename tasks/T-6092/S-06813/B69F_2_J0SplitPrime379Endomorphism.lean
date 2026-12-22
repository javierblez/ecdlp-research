import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B69F_2

def psi379 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P + (7 : ℤ) • φ P

def psi379d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P - (7 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 379` (`[22 + 7ω]` / `[15 - 7ω]`, `41*37 - 4*379 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[379] = ker(ψ379) ⊕ ker(ψ379d)` Splitting Theorem. -/
theorem j0_split_prime_379_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi379 φ P + psi379d φ P = (37 : ℤ) • P) ∧
    (∀ P : G, psi379d φ (psi379 φ P) = (379 : ℤ) • P ∧ psi379 φ (psi379d φ P) = (379 : ℤ) • P) ∧
    (∀ P : G, psi379 φ (psi379 φ P) - (37 : ℤ) • psi379 φ P + (379 : ℤ) • P = 0) ∧
    (∀ P : G, psi379 φ P = 0 → (379 : ℤ) • P = 0) ∧
    (∀ P : G, psi379d φ P = 0 → (379 : ℤ) • P = 0) ∧
    (∀ P : G, psi379 φ P = 0 → psi379d φ P = 0 → P = 0) ∧
    (∀ P : G, (379 : ℤ) • P = 0 →
      P = (41 : ℤ) • psi379d φ P + (41 : ℤ) • psi379 φ P ∧
      psi379 φ ((41 : ℤ) • psi379d φ P) = 0 ∧
      psi379d φ ((41 : ℤ) • psi379 φ P) = 0 ∧
      (7 : ℤ) • φ ((41 : ℤ) • psi379d φ P) = (-22 : ℤ) • ((41 : ℤ) • psi379d φ P) ∧
      (7 : ℤ) • φ ((41 : ℤ) • psi379 φ P) = (15 : ℤ) • ((41 : ℤ) • psi379 φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi379 φ P + psi379d φ P = (37 : ℤ) • P := fun P => by
    unfold psi379 psi379d
    have h37 : (37 : ℤ) • P = (22 : ℤ) • P + (15 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h37]; abel
  have hnorm1 : ∀ P : G, psi379d φ (psi379 φ P) = (379 : ℤ) • P := fun P => by
    unfold psi379d psi379
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h379 : (379 : ℤ) • P = (330 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h154 : (154 : ℤ) • φ P = (105 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h379, h154]; abel
  have hnorm2 : ∀ P : G, psi379 φ (psi379d φ P) = (379 : ℤ) • P := fun P => by
    unfold psi379 psi379d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h379 : (379 : ℤ) • P = (330 : ℤ) • P + (49 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h154 : (154 : ℤ) • φ P = (105 : ℤ) • φ P + (49 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h379, h154]; abel
  have hch : ∀ P : G, psi379 φ (psi379 φ P) - (37 : ℤ) • psi379 φ P + (379 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi379 φ P)
    have h2 := hnorm1 P
    calc psi379 φ (psi379 φ P) - (37 : ℤ) • psi379 φ P + (379 : ℤ) • P
        = psi379 φ (psi379 φ P) - (psi379 φ (psi379 φ P) + psi379d φ (psi379 φ P)) + psi379d φ (psi379 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi379 φ P = 0 → (379 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi379d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi379d φ P = 0 → (379 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi379; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi379 φ P = 0 → psi379d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h379 : (379 : ℤ) • P = 0 := hinc1 P h1
    have h37 : (37 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (41 * 37 + (-4) * 379 : ℤ) • P := by norm_num
      _ = (41 : ℤ) • ((37 : ℤ) • P) + (-4 : ℤ) • ((379 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h37, h379, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h379
  have hdecomp : P = (41 : ℤ) • psi379d φ P + (41 : ℤ) • psi379 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (41 * 37 : ℤ) = 1 + 4 * 379 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h379, zsmul_zero, add_zero]
  have hk1 : psi379 φ ((41 : ℤ) • psi379d φ P) = 0 := by
    unfold psi379
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 41, mul_comm (7 : ℤ) 41,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (22 : ℤ) • psi379d φ P + (7 : ℤ) • φ (psi379d φ P) = psi379 φ (psi379d φ P) := rfl
    rw [this, hnorm2 P, h379, zsmul_zero]
  have hk2 : psi379d φ ((41 : ℤ) • psi379 φ P) = 0 := by
    unfold psi379d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 41, mul_comm (7 : ℤ) 41,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (15 : ℤ) • psi379 φ P - (7 : ℤ) • φ (psi379 φ P) = psi379d φ (psi379 φ P) := rfl
    rw [this, hnorm1 P, h379, zsmul_zero]
  have he1 : (7 : ℤ) • φ ((41 : ℤ) • psi379d φ P) = (-22 : ℤ) • ((41 : ℤ) • psi379d φ P) := by
    unfold psi379 at hk1
    calc (7 : ℤ) • φ ((41 : ℤ) • psi379d φ P)
        = ((22 : ℤ) • ((41 : ℤ) • psi379d φ P) + (7 : ℤ) • φ ((41 : ℤ) • psi379d φ P)) -
          (22 : ℤ) • ((41 : ℤ) • psi379d φ P) := by abel
      _ = 0 - (22 : ℤ) • ((41 : ℤ) • psi379d φ P) := by rw [hk1]
      _ = (-22 : ℤ) • ((41 : ℤ) • psi379d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (7 : ℤ) • φ ((41 : ℤ) • psi379 φ P) = (15 : ℤ) • ((41 : ℤ) • psi379 φ P) := by
    unfold psi379d at hk2
    calc (7 : ℤ) • φ ((41 : ℤ) • psi379 φ P)
        = (15 : ℤ) • ((41 : ℤ) • psi379 φ P) -
          ((15 : ℤ) • ((41 : ℤ) • psi379 φ P) - (7 : ℤ) • φ ((41 : ℤ) • psi379 φ P)) := by abel
      _ = (15 : ℤ) • ((41 : ℤ) • psi379 φ P) - 0 := by rw [hk2]
      _ = (15 : ℤ) • ((41 : ℤ) • psi379 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B69F_2
