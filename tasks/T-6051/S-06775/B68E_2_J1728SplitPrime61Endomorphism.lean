import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B68E_2

def psi61 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (6 : ℤ) • P + (5 : ℤ) • φ P

def psi61d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (6 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 1728` Split-Prime `l = 61` (`[6 + 5i]` / `[6 - 5i]`, `56*12 - 11*61 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[61] = ker(ψ61) ⊕ ker(ψ61d)` Splitting Theorem. -/
theorem j1728_split_prime_61_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) = -P) :
    (∀ P : G, psi61 φ P + psi61d φ P = (12 : ℤ) • P) ∧
    (∀ P : G, psi61d φ (psi61 φ P) = (61 : ℤ) • P ∧ psi61 φ (psi61d φ P) = (61 : ℤ) • P) ∧
    (∀ P : G, psi61 φ (psi61 φ P) - (12 : ℤ) • psi61 φ P + (61 : ℤ) • P = 0) ∧
    (∀ P : G, psi61 φ P = 0 → (61 : ℤ) • P = 0) ∧
    (∀ P : G, psi61d φ P = 0 → (61 : ℤ) • P = 0) ∧
    (∀ P : G, psi61 φ P = 0 → psi61d φ P = 0 → P = 0) ∧
    (∀ P : G, (61 : ℤ) • P = 0 →
      P = (56 : ℤ) • psi61d φ P + (56 : ℤ) • psi61 φ P ∧
      psi61 φ ((56 : ℤ) • psi61d φ P) = 0 ∧
      psi61d φ ((56 : ℤ) • psi61 φ P) = 0 ∧
      (5 : ℤ) • φ ((56 : ℤ) • psi61d φ P) = (-6 : ℤ) • ((56 : ℤ) • psi61d φ P) ∧
      (5 : ℤ) • φ ((56 : ℤ) • psi61 φ P) = (6 : ℤ) • ((56 : ℤ) • psi61 φ P)) := by
  have htr : ∀ P : G, psi61 φ P + psi61d φ P = (12 : ℤ) • P := fun P => by
    unfold psi61 psi61d
    have h12 : (12 : ℤ) • P = (6 : ℤ) • P + (6 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h12]; abel
  have hnorm1 : ∀ P : G, psi61d φ (psi61 φ P) = (61 : ℤ) • P := fun P => by
    unfold psi61d psi61
    rw [map_add, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_add, zsmul_neg, ← mul_zsmul]
    have h61 : (61 : ℤ) • P = (36 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h61]; abel
  have hnorm2 : ∀ P : G, psi61 φ (psi61d φ P) = (61 : ℤ) • P := fun P => by
    unfold psi61 psi61d
    rw [map_sub, map_zsmul, map_zsmul, hcm P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h61 : (61 : ℤ) • P = (36 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h61]; abel
  have hch : ∀ P : G, psi61 φ (psi61 φ P) - (12 : ℤ) • psi61 φ P + (61 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi61 φ P)
    have h2 := hnorm1 P
    calc psi61 φ (psi61 φ P) - (12 : ℤ) • psi61 φ P + (61 : ℤ) • P
        = psi61 φ (psi61 φ P) - (psi61 φ (psi61 φ P) + psi61d φ (psi61 φ P)) + psi61d φ (psi61 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi61 φ P = 0 → (61 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi61d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi61d φ P = 0 → (61 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi61; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi61 φ P = 0 → psi61d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h61 : (61 : ℤ) • P = 0 := hinc1 P h1
    have h12 : (12 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (56 * 12 + (-11) * 61 : ℤ) • P := by norm_num
      _ = (56 : ℤ) • ((12 : ℤ) • P) + (-11 : ℤ) • ((61 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h12, h61, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h61
  have hdecomp : P = (56 : ℤ) • psi61d φ P + (56 : ℤ) • psi61 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (56 * 12 : ℤ) = 1 + 11 * 61 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h61, zsmul_zero, add_zero]
  have hk1 : psi61 φ ((56 : ℤ) • psi61d φ P) = 0 := by
    unfold psi61
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (6 : ℤ) 56, mul_comm (5 : ℤ) 56,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (6 : ℤ) • psi61d φ P + (5 : ℤ) • φ (psi61d φ P) = psi61 φ (psi61d φ P) := rfl
    rw [this, hnorm2 P, h61, zsmul_zero]
  have hk2 : psi61d φ ((56 : ℤ) • psi61 φ P) = 0 := by
    unfold psi61d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (6 : ℤ) 56, mul_comm (5 : ℤ) 56,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (6 : ℤ) • psi61 φ P - (5 : ℤ) • φ (psi61 φ P) = psi61d φ (psi61 φ P) := rfl
    rw [this, hnorm1 P, h61, zsmul_zero]
  have he1 : (5 : ℤ) • φ ((56 : ℤ) • psi61d φ P) = (-6 : ℤ) • ((56 : ℤ) • psi61d φ P) := by
    unfold psi61 at hk1
    calc (5 : ℤ) • φ ((56 : ℤ) • psi61d φ P)
        = ((6 : ℤ) • ((56 : ℤ) • psi61d φ P) + (5 : ℤ) • φ ((56 : ℤ) • psi61d φ P)) -
          (6 : ℤ) • ((56 : ℤ) • psi61d φ P) := by abel
      _ = 0 - (6 : ℤ) • ((56 : ℤ) • psi61d φ P) := by rw [hk1]
      _ = (-6 : ℤ) • ((56 : ℤ) • psi61d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (5 : ℤ) • φ ((56 : ℤ) • psi61 φ P) = (6 : ℤ) • ((56 : ℤ) • psi61 φ P) := by
    unfold psi61d at hk2
    calc (5 : ℤ) • φ ((56 : ℤ) • psi61 φ P)
        = (6 : ℤ) • ((56 : ℤ) • psi61 φ P) -
          ((6 : ℤ) • ((56 : ℤ) • psi61 φ P) - (5 : ℤ) • φ ((56 : ℤ) • psi61 φ P)) := by abel
      _ = (6 : ℤ) • ((56 : ℤ) • psi61 φ P) - 0 := by rw [hk2]
      _ = (6 : ℤ) • ((56 : ℤ) • psi61 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B68E_2
