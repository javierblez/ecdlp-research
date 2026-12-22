import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

namespace B42E_2

def kzgSingle {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT) (G10 : G1) (G20 τG2 : G2) (z : ℤ) (C : G1) (v : ℤ) (W : G1) : Prop :=
  e W (τG2 - z • G20) = e (C - v • G10) G20

def batchC {G1 : Type*} [AddCommGroup G1] (γ : ℤ) : List (G1 × ℤ × G1) → G1
  | [] => 0
  | (C, _, _) :: tl => C + γ • batchC γ tl

def batchV {G1 : Type*} (γ : ℤ) : List (G1 × ℤ × G1) → ℤ
  | [] => 0
  | (_, v, _) :: tl => v + γ * batchV γ tl

def batchW {G1 : Type*} [AddCommGroup G1] (γ : ℤ) : List (G1 × ℤ × G1) → G1
  | [] => 0
  | (_, _, W) :: tl => W + γ • batchW γ tl

/-- Gabizon-Williamson-Ciobotaru (`GWC19` / Plonk) Multi-Polynomial Batch KZG Opening:
    Arbitrary-`List` Single-Pairing Batch Verification & 2-Challenge Vandermonde Extraction Theorem. -/
theorem gwc19_plonk_multi_poly_batch_kzg
    {G1 G2 GT : Type*} [AddCommGroup G1] [AddCommGroup G2] [CommGroup GT]
    (e : G1 → G2 → GT)
    (he_add1 : ∀ A B C, e (A + B) C = e A C * e B C)
    (he_z1 : ∀ (k : ℤ) A B, e (k • A) B = (e A B) ^ k)
    (G10 : G1) (G20 τG2 : G2) (z : ℤ) :
    (∀ (γ : ℤ) (L : List (G1 × ℤ × G1)),
      (∀ t ∈ L, kzgSingle e G10 G20 τG2 z t.1 t.2.1 t.2.2) →
      kzgSingle e G10 G20 τG2 z (batchC γ L) (batchV γ L) (batchW γ L)) ∧
    (∀ (C0 W0 C1 W1 : G1) (v0 v1 γ1 γ2 : ℤ),
      let E0 := e W0 (τG2 - z • G20) * (e (C0 - v0 • G10) G20)⁻¹
      let E1 := e W1 (τG2 - z • G20) * (e (C1 - v1 • G10) G20)⁻¹
      kzgSingle e G10 G20 τG2 z (C0 + γ1 • C1) (v0 + γ1 * v1) (W0 + γ1 • W1) →
      kzgSingle e G10 G20 τG2 z (C0 + γ2 • C1) (v0 + γ2 * v1) (W0 + γ2 • W1) →
      E1 ^ (γ1 - γ2) = 1 ∧ E0 ^ (γ1 - γ2) = 1) := by
  have he0 : ∀ B, e 0 B = 1 := fun B => by
    have h := he_z1 0 0 B
    simpa using h
  constructor
  · intro γ L
    induction L with
    | nil =>
      intro _; unfold kzgSingle batchC batchV batchW
      simp [he0]
    | cons hd tl ih =>
      rcases hd with ⟨C, v, W⟩
      intro hall
      have hhd := hall (C, v, W) (by simp)
      have htl := ih (fun t ht => hall t (by simp [ht]))
      unfold kzgSingle at hhd htl ⊢
      dsimp only at hhd
      change e (W + γ • batchW γ tl) (τG2 - z • G20) =
          e (C + γ • batchC γ tl - (v + γ * batchV γ tl) • G10) G20
      have hcomb : C + γ • batchC γ tl - (v + γ * batchV γ tl) • G10 =
          (C - v • G10) + γ • (batchC γ tl - batchV γ tl • G10) := by
        rw [add_zsmul, mul_zsmul, zsmul_sub]; abel
      rw [hcomb, he_add1, he_add1, he_z1, he_z1, hhd, htl]
  · intro C0 W0 C1 W1 v0 v1 γ1 γ2
    dsimp only
    intro h1 h2
    set E0 := e W0 (τG2 - z • G20) * (e (C0 - v0 • G10) G20)⁻¹
    set E1 := e W1 (τG2 - z • G20) * (e (C1 - v1 • G10) G20)⁻¹
    have hrel : ∀ γ : ℤ,
        kzgSingle e G10 G20 τG2 z (C0 + γ • C1) (v0 + γ * v1) (W0 + γ • W1) →
        E0 * E1 ^ γ = 1 := by
      intro γ hk
      unfold kzgSingle at hk
      have hcomb : C0 + γ • C1 - (v0 + γ * v1) • G10 =
          (C0 - v0 • G10) + γ • (C1 - v1 • G10) := by
        rw [add_zsmul, mul_zsmul, zsmul_sub]; abel
      rw [hcomb, he_add1, he_add1, he_z1, he_z1] at hk
      dsimp only [E0, E1]
      rw [mul_zpow, inv_zpow]
      calc e W0 (τG2 - z • G20) * (e (C0 - v0 • G10) G20)⁻¹ *
            (e W1 (τG2 - z • G20) ^ γ * ((e (C1 - v1 • G10) G20) ^ γ)⁻¹)
          = (e W0 (τG2 - z • G20) * e W1 (τG2 - z • G20) ^ γ) *
            ((e (C0 - v0 • G10) G20)⁻¹ * ((e (C1 - v1 • G10) G20) ^ γ)⁻¹) := by
            rw [mul_mul_mul_comm]
        _ = (e W0 (τG2 - z • G20) * e W1 (τG2 - z • G20) ^ γ) *
            (e (C0 - v0 • G10) G20 * (e (C1 - v1 • G10) G20) ^ γ)⁻¹ := by
            rw [mul_inv, mul_comm ((e (C0 - v0 • G10) G20)⁻¹)]
        _ = 1 := by rw [hk, mul_inv_cancel]
    have hE1 : E0 * E1 ^ γ1 = 1 := hrel γ1 h1
    have hE2 : E0 * E1 ^ γ2 = 1 := hrel γ2 h2
    have h1_ext : E1 ^ (γ1 - γ2) = 1 := by
      have h0 : E0 = (E1 ^ γ2)⁻¹ := eq_inv_of_mul_eq_one_left hE2
      rw [h0, mul_comm, ← zpow_sub] at hE1
      exact hE1
    have h0_ext : E0 ^ (γ1 - γ2) = 1 := by
      have ha : E0⁻¹ = E1 ^ γ1 := (eq_inv_of_mul_eq_one_right hE1).symm
      have hb : E0⁻¹ = E1 ^ γ2 := (eq_inv_of_mul_eq_one_right hE2).symm
      have hinv : (E0⁻¹) ^ (γ1 - γ2) = 1 := by
        calc (E0⁻¹) ^ (γ1 - γ2) = (E0⁻¹) ^ γ1 * ((E0⁻¹) ^ γ2)⁻¹ := zpow_sub _ _ _
          _ = (E1 ^ γ2) ^ γ1 * ((E1 ^ γ1) ^ γ2)⁻¹ := by nth_rw 1 [hb]; rw [ha]
          _ = E1 ^ (γ2 * γ1) * (E1 ^ (γ1 * γ2))⁻¹ := by rw [← zpow_mul, ← zpow_mul]
          _ = E1 ^ (γ1 * γ2) * (E1 ^ (γ1 * γ2))⁻¹ := by rw [mul_comm γ2 γ1]
          _ = 1 := mul_inv_cancel _
      rw [inv_zpow] at hinv
      exact inv_eq_one.mp hinv
    exact ⟨h1_ext, h0_ext⟩

end B42E_2
