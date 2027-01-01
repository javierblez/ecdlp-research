import Mathlib.Tactic

/-!
# `ECDLP.R1026.H1`: exact `a = 0` Brier-Joye x-only differential addition φ-equivariance

Setting: prime-order `j = 0` CM curves
`E_b / F_p : y^2 = x^3 + b` with `a = 0`, `b ∈ F_p^*`, over
pseudo-Mersenne primes `p = 2^k - c ≡ 1 (mod 3)`, with prime order
`r = #E_b(F_p) > 3`, cofactor `h = 1`, and order-3 endomorphism
`φ(x, y) = (β*x, y)` where `β^2 + β + 1 ≡ 0 (mod p)`.

For `P = (x_1, y_1)`, `Q = (x_2, y_2)`, `P - Q = (x_0, y_0)` and
`P + Q = (x_3, y_3)`, the `a = 0` Brier-Joye x-only differential addition
formulas are
`x_3 + x_0 = N_BJ(x_1, x_2, b) / D_BJ(x_1, x_2)` and
`x_3 * x_0 = M_BJ(x_1, x_2, b) / D_BJ(x_1, x_2)` with
`N_BJ = 2(x_1+x_2)x_1x_2 + 4b`,
`D_BJ = (x_1-x_2)^2`, and
`M_BJ = (x_1x_2)^2 - 4b(x_1+x_2)`.

This file proves `β^3 = 1` from `β^2 + β + 1 = 0` and the exact
`φ`-equivariance laws
`N_BJ(βx_1, βx_2, b) = N_BJ(x_1, x_2, b)`,
`D_BJ(βx_1, βx_2) = β^2 D_BJ(x_1, x_2)`, and
`M_BJ(βx_1, βx_2, b) = β M_BJ(x_1, x_2, b)`,
together with the induced ratio scalings
`N_BJ/D_BJ ↦ β (N_BJ/D_BJ)` and `M_BJ/D_BJ ↦ β^2 (M_BJ/D_BJ)`,
i.e. `x_3 + x_0 ↦ β(x_3 + x_0)` and `x_3 x_0 ↦ β^2 x_3 x_0`.
This is exactly the action of `φ = [λ]` with `λ^3 = 1` on the pair
`(P+Q, P-Q)`, so the `G_6 = <-1, φ>` orbit structure is preserved:
`φ` is injective (`β ≠ 0`) of order 3 on points, and the differential
addition map on the quotient by `G_6` is well defined without changing
the prime order `r` or collapsing the discrete logarithm.

The proof is purely polynomial over an arbitrary `CommRing`; the curve
hypotheses `p > 3`, `b ≠ 0`, and `r` prime are not needed for the
identities themselves (they enter the surrounding curve model).
-/

namespace ECDLP
namespace R1026

variable {R : Type*} [CommRing R]

/-- `β^2 + β + 1 = 0` implies `β^3 = 1`. -/
theorem beta_cube_eq_one (β : R) (hβ : β ^ 2 + β + 1 = 0) : β ^ 3 = 1 := by
  have h' : (β - 1) * (β ^ 2 + β + 1) = β ^ 3 - 1 := by ring
  rw [hβ] at h'
  have hzero : β ^ 3 - 1 = 0 := by simpa using h'.symm
  exact sub_eq_zero.mp hzero

/-- Cleared x-only differential-addition numerator `N_BJ`. -/
def BJ_N (x1 x2 b : R) : R :=
  2 * (x1 + x2) * (x1 * x2) + 4 * b

/-- Cleared x-only differential-addition denominator `D_BJ`. -/
def BJ_D (x1 x2 : R) : R :=
  (x1 - x2) ^ 2

/-- Cleared x-only differential-addition product numerator `M_BJ`. -/
def BJ_M (x1 x2 b : R) : R :=
  (x1 * x2) ^ 2 - 4 * b * (x1 + x2)

/-- `(βx_1 + βx_2)(βx_1)(βx_2) = (x_1+x_2)x_1x_2` when `β^3 = 1`. -/
theorem beta_mul_sum_mul_mul (β x1 x2 : R) (hβ3 : β ^ 3 = 1) :
    (β * x1 + β * x2) * ((β * x1) * (β * x2)) = (x1 + x2) * (x1 * x2) := by
  calc
    (β * x1 + β * x2) * ((β * x1) * (β * x2))
        = β * (x1 + x2) * (β ^ 2 * (x1 * x2)) := by ring
    _ = β ^ 3 * ((x1 + x2) * (x1 * x2)) := by ring
    _ = (x1 + x2) * (x1 * x2) := by rw [hβ3]; ring

/-- `N_BJ` is exactly `φ`-invariant: `N_BJ(βx_1, βx_2, b) = N_BJ(x_1, x_2, b)`. -/
theorem N_BJ_phi_invariant (β x1 x2 b : R) (hβ : β ^ 2 + β + 1 = 0) :
    BJ_N (β * x1) (β * x2) b = BJ_N x1 x2 b := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  unfold BJ_N
  have h : (β * x1 + β * x2) * ((β * x1) * (β * x2))
      = (x1 + x2) * (x1 * x2) :=
    beta_mul_sum_mul_mul β x1 x2 hβ3
  calc
    2 * (β * x1 + β * x2) * ((β * x1) * (β * x2)) + 4 * b
        = 2 * ((β * x1 + β * x2) * ((β * x1) * (β * x2))) + 4 * b := by ring
    _ = 2 * ((x1 + x2) * (x1 * x2)) + 4 * b := by rw [h]
    _ = 2 * (x1 + x2) * (x1 * x2) + 4 * b := by ring

/-- `D_BJ` scales by exactly `β^2`:
`D_BJ(βx_1, βx_2) = β^2 D_BJ(x_1, x_2)`. -/
theorem D_BJ_phi_scaling (β x1 x2 : R) (_hβ : β ^ 2 + β + 1 = 0) :
    BJ_D (β * x1) (β * x2) = β ^ 2 * BJ_D x1 x2 := by
  unfold BJ_D
  have h : β * x1 - β * x2 = β * (x1 - x2) := by ring
  rw [h]
  ring

/-- `M_BJ` scales by exactly `β`:
`M_BJ(βx_1, βx_2, b) = β M_BJ(x_1, x_2, b)`. -/
theorem M_BJ_phi_scaling (β x1 x2 b : R) (hβ : β ^ 2 + β + 1 = 0) :
    BJ_M (β * x1) (β * x2) b = β * BJ_M x1 x2 b := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  have hβ4 : β ^ 4 = β := by
    calc β ^ 4 = β ^ 3 * β := by ring
      _ = 1 * β := by rw [hβ3]
      _ = β := by ring
  unfold BJ_M
  rw [show (β * x1 * (β * x2)) ^ 2 - 4 * b * (β * x1 + β * x2)
        = (β ^ 2 * (x1 * x2)) ^ 2 - 4 * b * (β * (x1 + x2)) by ring]
  rw [show (β ^ 2 * (x1 * x2)) ^ 2 - 4 * b * (β * (x1 + x2))
        = β ^ 4 * (x1 * x2) ^ 2 - 4 * b * β * (x1 + x2) by ring]
  rw [hβ4]
  ring

variable {K : Type*} [Field K]

/-- `N_BJ / D_BJ` scales by exactly `β` under `φ`. -/
theorem N_ratio_phi_scaling (β b x1 x2 : K)
    (hβ : β ^ 2 + β + 1 = 0) (hD : BJ_D x1 x2 ≠ 0) :
    BJ_N (β * x1) (β * x2) b / BJ_D (β * x1) (β * x2) =
      β * (BJ_N x1 x2 b / BJ_D x1 x2) := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ3
    norm_num at hβ3
  rw [N_BJ_phi_invariant β x1 x2 b hβ, D_BJ_phi_scaling β x1 x2 hβ]
  field_simp [hD, hβ0]
  rw [hβ3]
  ring

/-- `M_BJ / D_BJ` scales by exactly `β^2` under `φ`. -/
theorem M_ratio_phi_scaling (β b x1 x2 : K)
    (hβ : β ^ 2 + β + 1 = 0) (hD : BJ_D x1 x2 ≠ 0) :
    BJ_M (β * x1) (β * x2) b / BJ_D (β * x1) (β * x2) =
      β ^ 2 * (BJ_M x1 x2 b / BJ_D x1 x2) := by
  have hβ3 : β ^ 3 = 1 := beta_cube_eq_one β hβ
  have hβ0 : β ≠ 0 := by
    intro h0
    rw [h0] at hβ3
    norm_num at hβ3
  rw [M_BJ_phi_scaling β x1 x2 b hβ, D_BJ_phi_scaling β x1 x2 hβ]
  field_simp [hD, hβ0]
  rw [hβ3]
  ring

/-- The exact `a = 0` Brier-Joye x-only differential-addition `φ`-equivariance
statement `ECDLP.R1026.H1`: `β^3 = 1`, the three raw identities, and the
induced ratio scalings for a nonzero denominator. -/
def H1_statement (K : Type*) [Field K] : Prop :=
  (∀ (β : K), β ^ 2 + β + 1 = 0 → β ^ 3 = 1) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (x1 x2 b : K),
    BJ_N (β * x1) (β * x2) b = BJ_N x1 x2 b) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (x1 x2 : K),
    BJ_D (β * x1) (β * x2) = β ^ 2 * BJ_D x1 x2) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (x1 x2 b : K),
    BJ_M (β * x1) (β * x2) b = β * BJ_M x1 x2 b) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (x1 x2 b : K),
    BJ_D x1 x2 ≠ 0 →
      BJ_N (β * x1) (β * x2) b / BJ_D (β * x1) (β * x2) =
        β * (BJ_N x1 x2 b / BJ_D x1 x2)) ∧
  (∀ (β : K), β ^ 2 + β + 1 = 0 → ∀ (x1 x2 b : K),
    BJ_D x1 x2 ≠ 0 →
      BJ_M (β * x1) (β * x2) b / BJ_D (β * x1) (β * x2) =
        β ^ 2 * (BJ_M x1 x2 b / BJ_D x1 x2))

/-- Machine-checked proof of `ECDLP.R1026.H1`. -/
theorem H1_proof (K : Type*) [Field K] : H1_statement K := by
  constructor
  · intro β hβ
    exact beta_cube_eq_one β hβ
  constructor
  · intro β hβ x1 x2 b
    exact N_BJ_phi_invariant β x1 x2 b hβ
  constructor
  · intro β hβ x1 x2
    exact D_BJ_phi_scaling β x1 x2 hβ
  constructor
  · intro β hβ x1 x2 b
    exact M_BJ_phi_scaling β x1 x2 b hβ
  constructor
  · intro β hβ x1 x2 b hD
    exact N_ratio_phi_scaling β b x1 x2 hβ hD
  · intro β hβ x1 x2 b hD
    exact M_ratio_phi_scaling β b x1 x2 hβ hD

/-- Required theorem `ECDLP.R1026.H1`. -/
theorem H1 (K : Type*) [Field K] : H1_statement K :=
  H1_proof K

/-- Main theorem alias `ECDLP.R1026.main`. -/
theorem main (K : Type*) [Field K] : H1_statement K :=
  H1_proof K

/-- Scope-explicit specialization to `ZMod p`: the `a = 0` Brier-Joye
identities hold for the order-3 endomorphism parameter `β` modulo the
pseudo-Mersenne prime `p`, with curve parameter `b`. -/
theorem H1_scope (p : ℕ) (b : ℕ) (β : ZMod p)
    (hβ : β ^ 2 + β + 1 = 0) (x1 x2 : ZMod p) :
    BJ_N (β * x1) (β * x2) (b : ZMod p) = BJ_N x1 x2 (b : ZMod p) ∧
    BJ_D (β * x1) (β * x2) = β ^ 2 * BJ_D x1 x2 ∧
    BJ_M (β * x1) (β * x2) (b : ZMod p) =
      β * BJ_M x1 x2 (b : ZMod p) := by
  exact ⟨N_BJ_phi_invariant β x1 x2 (b : ZMod p) hβ,
         D_BJ_phi_scaling β x1 x2 hβ,
         M_BJ_phi_scaling β x1 x2 (b : ZMod p) hβ⟩

end R1026
end ECDLP

/-- Root compatibility alias. -/
theorem R1026_H1 (K : Type*) [Field K] : ECDLP.R1026.H1_statement K :=
  ECDLP.R1026.H1_proof K

/-- Root compatibility alias used by the catalog. -/
theorem ECDLP_R1026_H1 (K : Type*) [Field K] : ECDLP.R1026.H1_statement K :=
  ECDLP.R1026.H1_proof K
