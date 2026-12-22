import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B74F_2

def psi439 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (23 : ℤ) • P + (5 : ℤ) • φ P

def psi439d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (18 : ℤ) • P - (5 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 439` (`[23 + 5ω]` / `[18 - 5ω]`, `257*41 - 24*439 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[439] = ker(ψ439) ⊕ ker(ψ439d)` Splitting Theorem. -/
theorem j0_split_prime_439_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi439 φ P + psi439d φ P = (41 : ℤ) • P) ∧
    (∀ P : G, psi439d φ (psi439 φ P) = (439 : ℤ) • P ∧ psi439 φ (psi439d φ P) = (439 : ℤ) • P) ∧
    (∀ P : G, psi439 φ (psi439 φ P) - (41 : ℤ) • psi439 φ P + (439 : ℤ) • P = 0) ∧
    (∀ P : G, psi439 φ P = 0 → (439 : ℤ) • P = 0) ∧
    (∀ P : G, psi439d φ P = 0 → (439 : ℤ) • P = 0) ∧
    (∀ P : G, psi439 φ P = 0 → psi439d φ P = 0 → P = 0) ∧
    (∀ P : G, (439 : ℤ) • P = 0 →
      P = (257 : ℤ) • psi439d φ P + (257 : ℤ) • psi439 φ P ∧
      psi439 φ ((257 : ℤ) • psi439d φ P) = 0 ∧
      psi439d φ ((257 : ℤ) • psi439 φ P) = 0 ∧
      (5 : ℤ) • φ ((257 : ℤ) • psi439d φ P) = (-23 : ℤ) • ((257 : ℤ) • psi439d φ P) ∧
      (5 : ℤ) • φ ((257 : ℤ) • psi439 φ P) = (18 : ℤ) • ((257 : ℤ) • psi439 φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi439 φ P + psi439d φ P = (41 : ℤ) • P := fun P => by
    unfold psi439 psi439d
    have htr_eq : (41 : ℤ) • P = (23 : ℤ) • P + (18 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [htr_eq]; abel
  have hnorm1 : ∀ P : G, psi439d φ (psi439 φ P) = (439 : ℤ) • P := fun P => by
    unfold psi439d psi439
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (439 : ℤ) • P = (414 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (115 : ℤ) • φ P = (90 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hnorm2 : ∀ P : G, psi439 φ (psi439d φ P) = (439 : ℤ) • P := fun P => by
    unfold psi439 psi439d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have hl_eq : (439 : ℤ) • P = (414 : ℤ) • P + (25 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have hphi_eq : (115 : ℤ) • φ P = (90 : ℤ) • φ P + (25 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [hl_eq, hphi_eq]; abel
  have hch : ∀ P : G, psi439 φ (psi439 φ P) - (41 : ℤ) • psi439 φ P + (439 : ℤ) • P = 0 := fun P => by
    have h1 : (41 : ℤ) • psi439 φ P = psi439 φ (psi439 φ P) + psi439d φ (psi439 φ P) := (htr (psi439 φ P)).symm
    have h2 : (439 : ℤ) • P = psi439d φ (psi439 φ P) := (hnorm1 P).symm
    calc psi439 φ (psi439 φ P) - (41 : ℤ) • psi439 φ P + (439 : ℤ) • P
        = psi439 φ (psi439 φ P) - (psi439 φ (psi439 φ P) + psi439d φ (psi439 φ P)) + psi439d φ (psi439 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi439 φ P = 0 → (439 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi439d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi439d φ P = 0 → (439 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi439; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi439 φ P = 0 → psi439d φ P = 0 → P = 0 := fun P h1 h2 => by
    have hl : (439 : ℤ) • P = 0 := hinc1 P h1
    have htr0 : (41 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (257 * 41 + (-24) * 439 : ℤ) • P := by norm_num
      _ = (257 : ℤ) • ((41 : ℤ) • P) + (-24 : ℤ) • ((439 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [htr0, hl, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P hl
  have hdecomp : P = (257 : ℤ) • psi439d φ P + (257 : ℤ) • psi439 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (257 * 41 : ℤ) = 1 + 24 * 439 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, hl, zsmul_zero, add_zero]
  have hk1 : psi439 φ ((257 : ℤ) • psi439d φ P) = 0 := by
    unfold psi439
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (23 : ℤ) 257, mul_comm (5 : ℤ) 257,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (23 : ℤ) • psi439d φ P + (5 : ℤ) • φ (psi439d φ P) = psi439 φ (psi439d φ P) := rfl
    rw [this, hnorm2 P, hl, zsmul_zero]
  have hk2 : psi439d φ ((257 : ℤ) • psi439 φ P) = 0 := by
    unfold psi439d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (18 : ℤ) 257, mul_comm (5 : ℤ) 257,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (18 : ℤ) • psi439 φ P - (5 : ℤ) • φ (psi439 φ P) = psi439d φ (psi439 φ P) := rfl
    rw [this, hnorm1 P, hl, zsmul_zero]
  have he1 : (5 : ℤ) • φ ((257 : ℤ) • psi439d φ P) = (-23 : ℤ) • ((257 : ℤ) • psi439d φ P) := by
    unfold psi439 at hk1
    calc (5 : ℤ) • φ ((257 : ℤ) • psi439d φ P)
        = ((23 : ℤ) • ((257 : ℤ) • psi439d φ P) + (5 : ℤ) • φ ((257 : ℤ) • psi439d φ P)) -
          (23 : ℤ) • ((257 : ℤ) • psi439d φ P) := by abel
      _ = 0 - (23 : ℤ) • ((257 : ℤ) • psi439d φ P) := by rw [hk1]
      _ = (-23 : ℤ) • ((257 : ℤ) • psi439d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (5 : ℤ) • φ ((257 : ℤ) • psi439 φ P) = (18 : ℤ) • ((257 : ℤ) • psi439 φ P) := by
    unfold psi439d at hk2
    calc (5 : ℤ) • φ ((257 : ℤ) • psi439 φ P)
        = (18 : ℤ) • ((257 : ℤ) • psi439 φ P) -
          ((18 : ℤ) • ((257 : ℤ) • psi439 φ P) - (5 : ℤ) • φ ((257 : ℤ) • psi439 φ P)) := by abel
      _ = (18 : ℤ) • ((257 : ℤ) • psi439 φ P) - 0 := by rw [hk2]
      _ = (18 : ℤ) • ((257 : ℤ) • psi439 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B74F_2
