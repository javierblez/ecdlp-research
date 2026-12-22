import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B61H_2

def k48Mul {K24 : Type*} [CommRing K24] (v : K24) (x y : K24 × K24) : K24 × K24 :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Universal `j = 0` `F_{p^48}` Cyclotomic Torus `G_{Φ_48}` (`BLS48-581`) Explicit Frobenius `π_p` Action,
    Easy-Part Projection, 16D Frobenius-GLV Folding & Granger-Scott Unitary Squaring Theorem. -/
theorem fp48_cyclotomic_torus_frobenius_and_16d_glv
    {M : Type*} [CommGroup M] (π : M →* M) (hπ48 : ∀ x : M, π^[48] x = x)
    {K24 : Type*} [CommRing K24] (v : K24) :
    (∀ x : M,
      let y := π^[24] x * x⁻¹
      let g := y * π^[8] y
      π^[24] g = g⁻¹ ∧ π^[16] g = π^[8] g * g⁻¹) ∧
    (∀ g : M, π^[24] g = g⁻¹ → π^[16] g = π^[8] g * g⁻¹ →
      π^[17] g = π^[9] g * (π g)⁻¹ ∧
      π^[18] g = π^[10] g * (π^[2] g)⁻¹ ∧
      π^[32] g = (π^[8] g)⁻¹ ∧
      π^[40] g = g * (π^[8] g)⁻¹) ∧
    (∀ (g : M) (p : ℤ), π^[24] g = g⁻¹ → π^[16] g = π^[8] g * g⁻¹ → π g = g ^ p →
      g ^ (p ^ 16 - p ^ 8 + 1) = 1 ∧
      g ^ (p ^ 24 + 1) = 1 ∧
      (∀ A B C : ℤ,
        g ^ (A + B * p ^ 8 + C * p ^ 16) = g ^ (A - C) * (π^[8] g) ^ (B + C))) ∧
    (∀ a b : K24, a ^ 2 - v * b ^ 2 = 1 →
      k48Mul v (a, b) (a, -b) = (1, 0) ∧
      k48Mul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b) ∧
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
    set y := π^[24] x * x⁻¹
    have hy24 : π^[24] y = y⁻¹ := by
      dsimp only [y]
      rw [hiter_mul, hiter_inv, hiter_add, show 24 + 24 = 48 by decide, hπ48 x, mul_inv_rev, inv_inv, mul_comm]
    constructor
    · rw [hiter_mul, hy24, hiter_add, show 24 + 8 = 8 + 24 by decide, ← hiter_add, hy24, hiter_inv]
      exact (mul_inv y (π^[8] y)).symm
    · have h16 : π^[16] (y * π^[8] y) = π^[16] y * y⁻¹ := by
        rw [hiter_mul, hiter_add, show 16 + 8 = 24 by decide, hy24]
      have h8 : π^[8] (y * π^[8] y) = π^[8] y * π^[16] y := by
        rw [hiter_mul, hiter_add, show 8 + 8 = 16 by decide]
      rw [h16, h8, mul_inv y (π^[8] y)]
      calc π^[16] y * y⁻¹ = (π^[8] y * (π^[8] y)⁻¹) * (π^[16] y * y⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = π^[8] y * π^[16] y * (y⁻¹ * (π^[8] y)⁻¹) := by ac_rfl
  · intro g h24 h16
    have h17 : π^[17] g = π^[9] g * (π g)⁻¹ := by
      have := congrArg π h16; rw [map_mul, map_inv] at this
      have h1 : π (π^[16] g) = π^[17] g := by rw [← Function.iterate_succ_apply' π 16 g]
      have h2 : π (π^[8] g) = π^[9] g := by rw [← Function.iterate_succ_apply' π 8 g]
      rw [h1, h2] at this; exact this
    have h18 : π^[18] g = π^[10] g * (π^[2] g)⁻¹ := by
      have := congrArg (π^[2]) h16
      rw [hiter_add, show 2 + 16 = 18 by decide, hiter_mul, hiter_add, show 2 + 8 = 10 by decide, hiter_inv] at this
      exact this
    have h32 : π^[32] g = (π^[8] g)⁻¹ := by
      have := congrArg (π^[8]) h24
      rw [hiter_add, show 8 + 24 = 32 by decide, hiter_inv] at this; exact this
    have h40 : π^[40] g = g * (π^[8] g)⁻¹ := by
      have := congrArg (π^[24]) h16
      rw [hiter_add, show 24 + 16 = 40 by decide, hiter_mul, hiter_add, show 24 + 8 = 32 by decide,
          hiter_inv, h32, h24, inv_inv] at this
      rw [this, mul_comm]
    exact ⟨h17, h18, h32, h40⟩
  · intro g p h24 h16 hpg
    have hk := hpow_g g p hpg
    have hphi : g ^ (p ^ 16 - p ^ 8 + 1) = 1 := by
      have h1 : g ^ (p ^ 16) = g ^ (p ^ 8) * g⁻¹ := by rw [← hk 16, ← hk 8]; exact h16
      calc g ^ (p ^ 16 - p ^ 8 + 1) = g ^ (p ^ 16) * (g ^ (p ^ 8))⁻¹ * g := by
              rw [zpow_add, zpow_sub, zpow_one]
        _ = (g ^ (p ^ 8) * g⁻¹) * (g ^ (p ^ 8))⁻¹ * g := by rw [h1]
        _ = (g ^ (p ^ 8) * (g ^ (p ^ 8))⁻¹) * (g⁻¹ * g) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
    have hunit : g ^ (p ^ 24 + 1) = 1 := by
      have h1 : g ^ (p ^ 24) = g⁻¹ := by rw [← hk 24]; exact h24
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, hunit, ?_⟩
    intro A B C
    rw [hk 8, ← zpow_mul, ← zpow_add]
    have hexp : A + B * p ^ 8 + C * p ^ 16 = ((A - C) + p ^ 8 * (B + C)) + C * (p ^ 16 - p ^ 8 + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]
  · intro a b hab
    have hvb : v * b ^ 2 = a ^ 2 - 1 := by
      calc v * b ^ 2 = a ^ 2 - (a ^ 2 - v * b ^ 2) := by ring
        _ = a ^ 2 - 1 := by rw [hab]
    refine ⟨?_, ?_, ?_⟩
    · unfold k48Mul; apply Prod.ext
      · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
          _ = 1 := hab
      · ring
    · unfold k48Mul; apply Prod.ext
      · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
          _ = a ^ 2 + (a ^ 2 - 1) := by rw [hvb]
          _ = 2 * a ^ 2 - 1 := by ring
      · ring
    · calc (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2
          = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (v * b ^ 2) := by ring
        _ = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (a ^ 2 - 1) := by rw [hvb]
        _ = 1 := by ring

end B61H_2
