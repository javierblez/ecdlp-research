import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.NormNum

namespace B67F_2

def psi367 {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (22 : ℤ) • P + (9 : ℤ) • φ P

def psi367d {G : Type*} [AddCommGroup G] (φ : G →+ G) (P : G) : G :=
  (13 : ℤ) • P - (9 : ℤ) • φ P

/-- `j = 0` Split-Prime `l = 367` (`[22 + 9ω]` / `[13 - 9ω]`, `21*35 - 2*367 = 1`)
    CM Endomorphism, Cayley-Hamilton & Canonical `E[367] = ker(ψ367) ⊕ ker(ψ367d)` Splitting Theorem. -/
theorem j0_split_prime_367_endomorphism {G : Type*} [AddCommGroup G]
    (φ : G →+ G) (hcm : ∀ P : G, φ (φ P) + φ P + P = 0) :
    (∀ P : G, psi367 φ P + psi367d φ P = (35 : ℤ) • P) ∧
    (∀ P : G, psi367d φ (psi367 φ P) = (367 : ℤ) • P ∧ psi367 φ (psi367d φ P) = (367 : ℤ) • P) ∧
    (∀ P : G, psi367 φ (psi367 φ P) - (35 : ℤ) • psi367 φ P + (367 : ℤ) • P = 0) ∧
    (∀ P : G, psi367 φ P = 0 → (367 : ℤ) • P = 0) ∧
    (∀ P : G, psi367d φ P = 0 → (367 : ℤ) • P = 0) ∧
    (∀ P : G, psi367 φ P = 0 → psi367d φ P = 0 → P = 0) ∧
    (∀ P : G, (367 : ℤ) • P = 0 →
      P = (21 : ℤ) • psi367d φ P + (21 : ℤ) • psi367 φ P ∧
      psi367 φ ((21 : ℤ) • psi367d φ P) = 0 ∧
      psi367d φ ((21 : ℤ) • psi367 φ P) = 0 ∧
      (9 : ℤ) • φ ((21 : ℤ) • psi367d φ P) = (-22 : ℤ) • ((21 : ℤ) • psi367d φ P) ∧
      (9 : ℤ) • φ ((21 : ℤ) • psi367 φ P) = (13 : ℤ) • ((21 : ℤ) • psi367 φ P)) := by
  have hφ2 : ∀ P : G, φ (φ P) = -φ P - P := fun P => by
    have h := hcm P
    calc φ (φ P) = (φ (φ P) + φ P + P) - φ P - P := by abel
      _ = 0 - φ P - P := by rw [h]
      _ = -φ P - P := by abel
  have htr : ∀ P : G, psi367 φ P + psi367d φ P = (35 : ℤ) • P := fun P => by
    unfold psi367 psi367d
    have h35 : (35 : ℤ) • P = (22 : ℤ) • P + (13 : ℤ) • P := by rw [← add_zsmul]; norm_num
    rw [h35]; abel
  have hnorm1 : ∀ P : G, psi367d φ (psi367 φ P) = (367 : ℤ) • P := fun P => by
    unfold psi367d psi367
    rw [map_add, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_add, zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h367 : (367 : ℤ) • P = (286 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h198 : (198 : ℤ) • φ P = (117 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h367, h198]; abel
  have hnorm2 : ∀ P : G, psi367 φ (psi367d φ P) = (367 : ℤ) • P := fun P => by
    unfold psi367 psi367d
    rw [map_sub, map_zsmul, map_zsmul, hφ2 P]
    simp only [zsmul_sub, zsmul_neg, ← mul_zsmul]
    have h367 : (367 : ℤ) • P = (286 : ℤ) • P + (81 : ℤ) • P := by rw [← add_zsmul]; norm_num
    have h198 : (198 : ℤ) • φ P = (117 : ℤ) • φ P + (81 : ℤ) • φ P := by rw [← add_zsmul]; norm_num
    norm_num; rw [h367, h198]; abel
  have hch : ∀ P : G, psi367 φ (psi367 φ P) - (35 : ℤ) • psi367 φ P + (367 : ℤ) • P = 0 := fun P => by
    have h1 := htr (psi367 φ P)
    have h2 := hnorm1 P
    calc psi367 φ (psi367 φ P) - (35 : ℤ) • psi367 φ P + (367 : ℤ) • P
        = psi367 φ (psi367 φ P) - (psi367 φ (psi367 φ P) + psi367d φ (psi367 φ P)) + psi367d φ (psi367 φ P) := by
          rw [h1, h2]
      _ = 0 := by abel
  have hinc1 : ∀ P : G, psi367 φ P = 0 → (367 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm1 P, h]; unfold psi367d; rw [map_zero, zsmul_zero, zsmul_zero, sub_self]
  have hinc2 : ∀ P : G, psi367d φ P = 0 → (367 : ℤ) • P = 0 := fun P h => by
    rw [← hnorm2 P, h]; unfold psi367; rw [map_zero, zsmul_zero, zsmul_zero, add_zero]
  have hinter : ∀ P : G, psi367 φ P = 0 → psi367d φ P = 0 → P = 0 := fun P h1 h2 => by
    have h367 : (367 : ℤ) • P = 0 := hinc1 P h1
    have h35 : (35 : ℤ) • P = 0 := by rw [← htr P, h1, h2, add_zero]
    calc P = (1 : ℤ) • P := (one_zsmul P).symm
      _ = (21 * 35 + (-2) * 367 : ℤ) • P := by norm_num
      _ = (21 : ℤ) • ((35 : ℤ) • P) + (-2 : ℤ) • ((367 : ℤ) • P) := by
            rw [add_zsmul, mul_zsmul, mul_zsmul]
      _ = 0 := by rw [h35, h367, zsmul_zero, zsmul_zero, add_zero]
  refine ⟨htr, fun P => ⟨hnorm1 P, hnorm2 P⟩, hch, hinc1, hinc2, hinter, ?_⟩
  intro P h367
  have hdecomp : P = (21 : ℤ) • psi367d φ P + (21 : ℤ) • psi367 φ P := by
    rw [← zsmul_add, add_comm, htr P, ← mul_zsmul]
    have hbez : (21 * 35 : ℤ) = 1 + 2 * 367 := by norm_num
    rw [hbez, add_zsmul, one_zsmul, mul_zsmul, h367, zsmul_zero, add_zero]
  have hk1 : psi367 φ ((21 : ℤ) • psi367d φ P) = 0 := by
    unfold psi367
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (22 : ℤ) 21, mul_comm (9 : ℤ) 21,
        mul_zsmul, mul_zsmul, ← zsmul_add]
    have : (22 : ℤ) • psi367d φ P + (9 : ℤ) • φ (psi367d φ P) = psi367 φ (psi367d φ P) := rfl
    rw [this, hnorm2 P, h367, zsmul_zero]
  have hk2 : psi367d φ ((21 : ℤ) • psi367 φ P) = 0 := by
    unfold psi367d
    rw [map_zsmul, ← mul_zsmul, ← mul_zsmul, mul_comm (13 : ℤ) 21, mul_comm (9 : ℤ) 21,
        mul_zsmul, mul_zsmul, ← zsmul_sub]
    have : (13 : ℤ) • psi367 φ P - (9 : ℤ) • φ (psi367 φ P) = psi367d φ (psi367 φ P) := rfl
    rw [this, hnorm1 P, h367, zsmul_zero]
  have he1 : (9 : ℤ) • φ ((21 : ℤ) • psi367d φ P) = (-22 : ℤ) • ((21 : ℤ) • psi367d φ P) := by
    unfold psi367 at hk1
    calc (9 : ℤ) • φ ((21 : ℤ) • psi367d φ P)
        = ((22 : ℤ) • ((21 : ℤ) • psi367d φ P) + (9 : ℤ) • φ ((21 : ℤ) • psi367d φ P)) -
          (22 : ℤ) • ((21 : ℤ) • psi367d φ P) := by abel
      _ = 0 - (22 : ℤ) • ((21 : ℤ) • psi367d φ P) := by rw [hk1]
      _ = (-22 : ℤ) • ((21 : ℤ) • psi367d φ P) := by rw [zero_sub, neg_zsmul]
  have he2 : (9 : ℤ) • φ ((21 : ℤ) • psi367 φ P) = (13 : ℤ) • ((21 : ℤ) • psi367 φ P) := by
    unfold psi367d at hk2
    calc (9 : ℤ) • φ ((21 : ℤ) • psi367 φ P)
        = (13 : ℤ) • ((21 : ℤ) • psi367 φ P) -
          ((13 : ℤ) • ((21 : ℤ) • psi367 φ P) - (9 : ℤ) • φ ((21 : ℤ) • psi367 φ P)) := by abel
      _ = (13 : ℤ) • ((21 : ℤ) • psi367 φ P) - 0 := by rw [hk2]
      _ = (13 : ℤ) • ((21 : ℤ) • psi367 φ P) := by abel
  exact ⟨hdecomp, hk1, hk2, he1, he2⟩

end B67F_2
