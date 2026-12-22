import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B71F_2

def psi409 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (23 : ℤ) • P + (8 : ℤ) • φ P

def psi409d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (15 : ℤ) • P - (8 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 409` (`[23 + 8ω]` / `[15 - 8ω]`, `183*38 - 17*409 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[409] = ker(ψ409) ⊕ ker(ψ409d)` Splitting Theorem. -/
theorem j0_split_prime_409_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi409 φ P + psi409d φ P = (38 : ℤ) • P) ∧
    (∀ P : G, psi409d φ (psi409 φ P) = (409 : ℤ) • P ∧ psi409 φ (psi409d φ P) = (409 : ℤ) • P) ∧
    (∀ P : G, psi409 φ (psi409 φ P) - (38 : ℤ) • psi409 φ P + (409 : ℤ) • P = 0) ∧
    (∀ P : G, psi409 φ P = 0 → (409 : ℤ) • P = 0) ∧
    (∀ P : G, psi409d φ P = 0 → (409 : ℤ) • P = 0) ∧
    (∀ P : G, psi409 φ P = 0 → psi409d φ P = 0 → P = 0) ∧
    (∀ P : G, (409 : ℤ) • P = 0 →
      P = (183 : ℤ) • psi409d φ P + (183 : ℤ) • psi409 φ P ∧
      psi409 φ ((183 : ℤ) • psi409d φ P) = 0 ∧
      psi409d φ ((183 : ℤ) • psi409 φ P) = 0 ∧
      (8 : ℤ) • φ ((183 : ℤ) • psi409d φ P) = (-23 : ℤ) • ((183 : ℤ) • psi409d φ P) ∧
      (8 : ℤ) • φ ((183 : ℤ) • psi409 φ P) = (15 : ℤ) • ((183 : ℤ) • psi409 φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi409 φ P + psi409d φ P = (38 : ℤ) • P := fun P => by
    unfold psi409 psi409d
    have htr_eq : (38 : ℤ) • P = (23 : ℤ) • P + (15 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi409d φ (psi409 φ P) = (409 : ℤ) • P := fun P => by
    unfold psi409d psi409
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (409 : ℤ) • P = (345 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (184 : ℤ) • φ P = (120 : ℤ) • φ P + (64 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi409 φ (psi409d φ P) = (409 : ℤ) • P := fun P => by
    unfold psi409 psi409d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (409 : ℤ) • P = (345 : ℤ) • P + (64 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (184 : ℤ) • φ P = (120 : ℤ) • φ P + (64 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi409 φ (psi409 φ P) - (38 : ℤ) • psi409 φ P + (409 : ℤ) • P = 0 := fun P => by
    have h1 : (38 : ℤ) • psi409 φ P = psi409 φ (psi409 φ P) + psi409d φ (psi409 φ P) := (htr (psi409 φ P)).symm
    have h2 : (409 : ℤ) • P = psi409d φ (psi409 φ P) := (hnorm1 P).symm
    calc psi409 φ (psi409 φ P) - (38 : ℤ) • psi409 φ P + (409 : ℤ) • P
        = psi409 φ (psi409 φ P) - (psi409 φ (psi409 φ P) + psi409d φ (psi409 φ P)) + psi409d φ (psi409 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi409 φ P = 0 → (409 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi409d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi409d φ P = 0 → (409 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi409; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi409 φ P = 0 → psi409d φ P = 0 → P = 0 := fun P h1 h2 => by
    have hl : (409 : ℤ) • P = 0 := hinc1 P h1
    have htr0 : (38 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (183 * 38 + (-17) * 409 : ℤ) • P := by norm_num
      _ = (183 : ℤ) • ((38 : ℤ) • P) + (-17 : ℤ) • ((409 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [htr0, hl, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P hl
  have hdecomp : P = (183 : ℤ) • psi409d φ P + (183 : ℤ) • psi409 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (183 * 38 : ℤ) = 1 + 17 * 409 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hl, zsmul_zero, add_zero]
  have hk1 : psi409 φ ((183 : ℤ) • psi409d φ P) = 0 := by
    unfold psi409
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (23 : ℤ) 183, mul_comm (8 : ℤ) 183,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (23 : ℤ) • psi409d φ P + (8 : ℤ) • φ (psi409d φ P) = psi409 φ (psi409d φ P) := rfl
    rw [this, hnorm2 P, hl, zsmul_zero]
  have hk2 : psi409d φ ((183 : ℤ) • psi409 φ P) = 0 := by
    unfold psi409d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (15 : ℤ) 183, mul_comm (8 : ℤ) 183,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (15 : ℤ) • psi409 φ P - (8 : ℤ) • φ (psi409 φ P) = psi409d φ (psi409 φ P) := rfl
    rw [this, hnorm1 P, hl, zsmul_zero]
  have he1 : (8 : ℤ) • φ ((183 : ℤ) • psi409d φ P) = (-23 : ℤ) • ((183 : ℤ) • psi409d φ P) := by
    unfold psi409 at hk1
    calc (8 : ℤ) • φ ((183 : ℤ) • psi409d φ P)
        = ((23 : ℤ) • ((183 : ℤ) • psi409d φ P) + (8 : ℤ) • φ ((183 : ℤ) • psi409d φ P)) -
          (23 : ℤ) • ((183 : ℤ) • psi409d φ P) := by abel
      _ = 0 - (23 : ℤ) • ((183 : ℤ) • psi409d φ P) := by rw [hk1]
      _ = (-23 : ℤ) • ((183 : ℤ) • psi409d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (8 : ℤ) • φ ((183 : ℤ) • psi409 φ P) = (15 : ℤ) • ((183 : ℤ) • psi409 φ P) := by
    unfold psi409d at hk2
    calc (8 : ℤ) • φ ((183 : ℤ) • psi409 φ P)
        = (15 : ℤ) • ((183 : ℤ) • psi409 φ P) -
          ((15 : ℤ) • ((183 : ℤ) • psi409 φ P) - (8 : ℤ) • φ ((183 : ℤ) • psi409 φ P)) := by abel
      _ = (15 : ℤ) • ((183 : ℤ) • psi409 φ P) - 0 := by rw [hk2]
      _ = (15 : ℤ) • ((183 : ℤ) • psi409 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B71F_2
