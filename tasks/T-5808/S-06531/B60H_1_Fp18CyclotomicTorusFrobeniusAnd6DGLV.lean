import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B60H_1

def k18Mul {K9 : Type*} [CommRing K9] (v : K9) (x y : K9 × K9) : K9 × K9 :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Universal `j = 0` `F_{p^18}` Cyclotomic Torus `G_{Φ_18}` (covering `KSS18`) Explicit Frobenius `π_p` Action,
    Easy-Part Projection, 6D Frobenius-GLV Folding & Granger-Scott Unitary Squaring Theorem. -/
theorem fp18_cyclotomic_torus_frobenius_and_6d_glv
    {M : Type*} [CommGroup M] (π : M →* M) (hπ18 : ∀ x : M, π^[18] x = x)
    {K9 : Type*} [CommRing K9] (v : K9) :
    (∀ x : M,
      let y := π^[9] x * x⁻¹
      let g := y * π^[3] y
      π^[9] g = g⁻¹ ∧ π^[6] g = π^[3] g * g⁻¹) ∧
    (∀ g : M, π^[9] g = g⁻¹ → π^[6] g = π^[3] g * g⁻¹ →
      π^[7] g = π^[4] g * (π g)⁻¹ ∧
      π^[8] g = π^[5] g * (π^[2] g)⁻¹ ∧
      π^[10] g = (π g)⁻¹ ∧
      π^[12] g = (π^[3] g)⁻¹ ∧
      π^[15] g = g * (π^[3] g)⁻¹) ∧
    (∀ (g : M) (p : ℤ), π^[9] g = g⁻¹ → π^[6] g = π^[3] g * g⁻¹ → π g = g ^ p →
      g ^ (p ^ 6 - p ^ 3 + 1) = 1 ∧
      g ^ (p ^ 9 + 1) = 1 ∧
      (∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 : ℤ,
        g ^ (c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 +
             c6 * p ^ 6 + c7 * p ^ 7 + c8 * p ^ 8) =
          g ^ (c0 - c6) * (π g) ^ (c1 - c7) * (π^[2] g) ^ (c2 - c8) *
          (π^[3] g) ^ (c3 + c6) * (π^[4] g) ^ (c4 + c7) * (π^[5] g) ^ (c5 + c8))) ∧
    (∀ a b : K9, a ^ 2 - v * b ^ 2 = 1 →
      k18Mul v (a, b) (a, -b) = (1, 0) ∧
      k18Mul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b) ∧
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
    set y := π^[9] x * x⁻¹
    have hy9 : π^[9] y = y⁻¹ := by
      dsimp only [y]
      rw [hiter_mul, hiter_inv, hiter_add, show 9 + 9 = 18 by decide, hπ18 x, mul_inv_rev, inv_inv, mul_comm]
    constructor
    · rw [hiter_mul, hy9, hiter_add, show 9 + 3 = 3 + 9 by decide, ← hiter_add, hy9, hiter_inv]
      exact (mul_inv y (π^[3] y)).symm
    · have h6 : π^[6] (y * π^[3] y) = π^[6] y * y⁻¹ := by
        rw [hiter_mul, hiter_add, show 6 + 3 = 9 by decide, hy9]
      have h3 : π^[3] (y * π^[3] y) = π^[3] y * π^[6] y := by
        rw [hiter_mul, hiter_add, show 3 + 3 = 6 by decide]
      rw [h6, h3, mul_inv y (π^[3] y)]
      calc π^[6] y * y⁻¹ = (π^[3] y * (π^[3] y)⁻¹) * (π^[6] y * y⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = π^[3] y * π^[6] y * (y⁻¹ * (π^[3] y)⁻¹) := by ac_rfl
  · intro g h9 h6
    have h7 : π^[7] g = π^[4] g * (π g)⁻¹ := by
      have := congrArg π h6; rw [map_mul, map_inv] at this
      have h1 : π (π^[6] g) = π^[7] g := by rw [← Function.iterate_succ_apply' π 6 g]
      have h2 : π (π^[3] g) = π^[4] g := by rw [← Function.iterate_succ_apply' π 3 g]
      rw [h1, h2] at this; exact this
    have h8 : π^[8] g = π^[5] g * (π^[2] g)⁻¹ := by
      have := congrArg (π^[2]) h6
      rw [hiter_add, show 2 + 6 = 8 by decide, hiter_mul, hiter_add, show 2 + 3 = 5 by decide, hiter_inv] at this
      exact this
    have h10 : π^[10] g = (π g)⁻¹ := by
      have := congrArg π h9; rw [map_inv] at this
      have h1 : π (π^[9] g) = π^[10] g := by rw [← Function.iterate_succ_apply' π 9 g]
      rw [h1] at this; exact this
    have h12 : π^[12] g = (π^[3] g)⁻¹ := by
      have := congrArg (π^[3]) h9
      rw [hiter_add, show 3 + 9 = 12 by decide, hiter_inv] at this; exact this
    have h15 : π^[15] g = g * (π^[3] g)⁻¹ := by
      have := congrArg (π^[9]) h6
      rw [hiter_add, show 9 + 6 = 15 by decide, hiter_mul, hiter_add, show 9 + 3 = 12 by decide,
          hiter_inv, h12, h9, inv_inv] at this
      rw [this, mul_comm]
    exact ⟨h7, h8, h10, h12, h15⟩
  · intro g p h9 h6 hpg
    have hk := hpow_g g p hpg
    have hphi : g ^ (p ^ 6 - p ^ 3 + 1) = 1 := by
      have h1 : g ^ (p ^ 6) = g ^ (p ^ 3) * g⁻¹ := by rw [← hk 6, ← hk 3]; exact h6
      calc g ^ (p ^ 6 - p ^ 3 + 1) = g ^ (p ^ 6) * (g ^ (p ^ 3))⁻¹ * g := by
              rw [zpow_add, zpow_sub, zpow_one]
        _ = (g ^ (p ^ 3) * g⁻¹) * (g ^ (p ^ 3))⁻¹ * g := by rw [h1]
        _ = (g ^ (p ^ 3) * (g ^ (p ^ 3))⁻¹) * (g⁻¹ * g) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
    have hunit : g ^ (p ^ 9 + 1) = 1 := by
      have h1 : g ^ (p ^ 9) = g⁻¹ := by rw [← hk 9]; exact h9
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, hunit, ?_⟩
    intro c0 c1 c2 c3 c4 c5 c6 c7 c8
    rw [hpg, hk 2, hk 3, hk 4, hk 5]
    simp only [← zpow_mul, ← zpow_add]
    have hexp :
        c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 +
        c6 * p ^ 6 + c7 * p ^ 7 + c8 * p ^ 8 =
        ((c0 - c6) + p * (c1 - c7) + p ^ 2 * (c2 - c8) +
         p ^ 3 * (c3 + c6) + p ^ 4 * (c4 + c7) + p ^ 5 * (c5 + c8)) +
        (c6 + c7 * p + c8 * p ^ 2) * (p ^ 6 - p ^ 3 + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]
  · intro a b hab
    have hvb : v * b ^ 2 = a ^ 2 - 1 := by
      calc v * b ^ 2 = a ^ 2 - (a ^ 2 - v * b ^ 2) := by ring
        _ = a ^ 2 - 1 := by rw [hab]
    refine ⟨?_, ?_, ?_⟩
    · unfold k18Mul; apply Prod.ext
      · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
          _ = 1 := hab
      · ring
    · unfold k18Mul; apply Prod.ext
      · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
          _ = a ^ 2 + (a ^ 2 - 1) := by rw [hvb]
          _ = 2 * a ^ 2 - 1 := by ring
      · ring
    · calc (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2
          = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (v * b ^ 2) := by ring
        _ = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (a ^ 2 - 1) := by rw [hvb]
        _ = 1 := by ring

end B60H_1
