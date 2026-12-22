import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B61H_1

def k36Mul {K18 : Type*} [CommRing K18] (v : K18) (x y : K18 × K18) : K18 × K18 :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Universal `j = 0` `F_{p^36}` Cyclotomic Torus `G_{Φ_36}` (256-bit `KSS36`) Explicit Frobenius `π_p` Action,
    Easy-Part Projection, 12D Frobenius-GLV Folding & Granger-Scott Unitary Squaring Theorem. -/
theorem fp36_cyclotomic_torus_frobenius_and_12d_glv
    {M : Type*} [CommGroup M] (π : M →* M) (hπ36 : ∀ x : M, π^[36] x = x)
    {K18 : Type*} [CommRing K18] (v : K18) :
    (∀ x : M,
      let y := π^[18] x * x⁻¹
      let g := y * π^[6] y
      π^[18] g = g⁻¹ ∧ π^[12] g = π^[6] g * g⁻¹) ∧
    (∀ g : M, π^[18] g = g⁻¹ → π^[12] g = π^[6] g * g⁻¹ →
      π^[13] g = π^[7] g * (π g)⁻¹ ∧
      π^[14] g = π^[8] g * (π^[2] g)⁻¹ ∧
      π^[24] g = (π^[6] g)⁻¹ ∧
      π^[30] g = g * (π^[6] g)⁻¹) ∧
    (∀ (g : M) (p : ℤ), π^[18] g = g⁻¹ → π^[12] g = π^[6] g * g⁻¹ → π g = g ^ p →
      g ^ (p ^ 12 - p ^ 6 + 1) = 1 ∧
      g ^ (p ^ 18 + 1) = 1 ∧
      (∀ A B C : ℤ,
        g ^ (A + B * p ^ 6 + C * p ^ 12) = g ^ (A - C) * (π^[6] g) ^ (B + C))) ∧
    (∀ a b : K18, a ^ 2 - v * b ^ 2 = 1 →
      k36Mul v (a, b) (a, -b) = (1, 0) ∧
      k36Mul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b) ∧
      (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2 = 1) := by
  have hiter_mul : ∀ (k : ℕ) (u w : M), π^[k] (u * w) = π^[k] u * π^[k] w := by
    intro k
    induction k with
    | zero => intro u w; rfl
    | succ k ih => intro u w; simp only [Function.iterate_succ_apply', ih, map_mul]
  have hiter_inv : ∀ (k : ℕ) (u : M), π^[k] u⁻¹ = (π^[k] u)⁻¹ := by
    intro k
    induction k with
    | zero => intro u; rfl
    | succ k ih => intro u; simp only [Function.iterate_succ_apply', ih, map_inv]
  have hiter_add : ∀ (m n : ℕ) (u : M), π^[m] (π^[n] u) = π^[m + n] u := fun m n u => by
    rw [← Function.comp_apply (f := π^[m]), ← Function.iterate_add]
  have hpow_g : ∀ (g : M) (p : ℤ), π g = g ^ p → ∀ k : ℕ, π^[k] g = g ^ (p ^ k) := by
    intro g p hpg k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_zpow, hpg, ← zpow_mul, pow_succ, mul_comm p (p ^ k)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    set y := π^[18] x * x⁻¹
    have hy18 : π^[18] y = y⁻¹ := by
      dsimp only [y]
      rw [hiter_mul, hiter_inv, hiter_add, show 18 + 18 = 36 by decide, hπ36 x, mul_inv_rev, inv_inv, mul_comm]
    constructor
    · rw [hiter_mul, hy18, hiter_add, show 18 + 6 = 6 + 18 by decide, ← hiter_add, hy18, hiter_inv]
      exact (mul_inv y (π^[6] y)).symm
    · have h12 : π^[12] (y * π^[6] y) = π^[12] y * y⁻¹ := by
        rw [hiter_mul, hiter_add, show 12 + 6 = 18 by decide, hy18]
      have h6 : π^[6] (y * π^[6] y) = π^[6] y * π^[12] y := by
        rw [hiter_mul, hiter_add, show 6 + 6 = 12 by decide]
      rw [h12, h6, mul_inv y (π^[6] y)]
      calc π^[12] y * y⁻¹ = (π^[6] y * (π^[6] y)⁻¹) * (π^[12] y * y⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = π^[6] y * π^[12] y * (y⁻¹ * (π^[6] y)⁻¹) := by ac_rfl
  · intro g h18 h12
    have h13 : π^[13] g = π^[7] g * (π g)⁻¹ := by
      have := congrArg π h12; rw [map_mul, map_inv] at this
      have h1 : π (π^[12] g) = π^[13] g := by rw [← Function.iterate_succ_apply' π 12 g]
      have h2 : π (π^[6] g) = π^[7] g := by rw [← Function.iterate_succ_apply' π 6 g]
      rw [h1, h2] at this; exact this
    have h14 : π^[14] g = π^[8] g * (π^[2] g)⁻¹ := by
      have := congrArg (π^[2]) h12
      rw [hiter_add, show 2 + 12 = 14 by decide, hiter_mul, hiter_add, show 2 + 6 = 8 by decide, hiter_inv] at this
      exact this
    have h24 : π^[24] g = (π^[6] g)⁻¹ := by
      have := congrArg (π^[6]) h18
      rw [hiter_add, show 6 + 18 = 24 by decide, hiter_inv] at this; exact this
    have h30 : π^[30] g = g * (π^[6] g)⁻¹ := by
      have := congrArg (π^[18]) h12
      rw [hiter_add, show 18 + 12 = 30 by decide, hiter_mul, hiter_add, show 18 + 6 = 24 by decide,
          hiter_inv, h24, h18, inv_inv] at this
      rw [this, mul_comm]
    exact ⟨h13, h14, h24, h30⟩
  · intro g p h18 h12 hpg
    have hk := hpow_g g p hpg
    have hphi : g ^ (p ^ 12 - p ^ 6 + 1) = 1 := by
      have h1 : g ^ (p ^ 12) = g ^ (p ^ 6) * g⁻¹ := by rw [← hk 12, ← hk 6]; exact h12
      calc g ^ (p ^ 12 - p ^ 6 + 1) = g ^ (p ^ 12) * (g ^ (p ^ 6))⁻¹ * g := by
              rw [zpow_add, zpow_sub, zpow_one]
        _ = (g ^ (p ^ 6) * g⁻¹) * (g ^ (p ^ 6))⁻¹ * g := by rw [h1]
        _ = (g ^ (p ^ 6) * (g ^ (p ^ 6))⁻¹) * (g⁻¹ * g) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
    have hunit : g ^ (p ^ 18 + 1) = 1 := by
      have h1 : g ^ (p ^ 18) = g⁻¹ := by rw [← hk 18]; exact h18
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, hunit, ?_⟩
    intro A B C
    rw [hk 6, ← zpow_mul, ← zpow_add]
    have hexp : A + B * p ^ 6 + C * p ^ 12 = ((A - C) + p ^ 6 * (B + C)) + C * (p ^ 12 - p ^ 6 + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]
  · intro a b hab
    have hvb : v * b ^ 2 = a ^ 2 - 1 := by
      calc v * b ^ 2 = a ^ 2 - (a ^ 2 - v * b ^ 2) := by ring
        _ = a ^ 2 - 1 := by rw [hab]
    refine ⟨?_, ?_, ?_⟩
    · unfold k36Mul; apply Prod.ext
      · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
          _ = 1 := hab
      · ring
    · unfold k36Mul; apply Prod.ext
      · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
          _ = a ^ 2 + (a ^ 2 - 1) := by rw [hvb]
          _ = 2 * a ^ 2 - 1 := by ring
      · ring
    · calc (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2
          = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (v * b ^ 2) := by ring
        _ = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (a ^ 2 - 1) := by rw [hvb]
        _ = 1 := by ring

end B61H_1
