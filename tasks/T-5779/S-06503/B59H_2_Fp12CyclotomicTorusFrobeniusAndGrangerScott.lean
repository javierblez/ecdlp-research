import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Group
import Mathlib.Tactic.Ring

namespace B59H_2

def k12Mul {K6 : Type*} [CommRing K6] (v : K6) (x y : K6 × K6) : K6 × K6 :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Universal `j = 0` `F_{p^12}` Cyclotomic Torus `G_{Φ_12}` Explicit Frobenius `π_p` Action,
    Easy-Part Projection, 4D Frobenius-GLV Folding & Granger-Scott Unitary Squaring Theorem. -/
theorem fp12_cyclotomic_torus_frobenius_and_granger_scott
    {M : Type*} [CommGroup M] (π : M →* M) (hπ12 : ∀ x : M, π^[12] x = x)
    {K6 : Type*} [CommRing K6] (v : K6) :
    (∀ x : M,
      let y := π^[6] x * x⁻¹
      let g := y * π^[2] y
      π^[6] g = g⁻¹ ∧ π^[4] g = π^[2] g * g⁻¹) ∧
    (∀ g : M, π^[6] g = g⁻¹ → π^[4] g = π^[2] g * g⁻¹ →
      π^[5] g = π^[3] g * (π g)⁻¹ ∧
      π^[7] g = (π g)⁻¹ ∧
      π^[8] g = (π^[2] g)⁻¹ ∧
      π^[10] g = g * (π^[2] g)⁻¹ ∧
      π^[11] g = π g * (π^[3] g)⁻¹) ∧
    (∀ (g : M) (p : ℤ), π^[6] g = g⁻¹ → π^[4] g = π^[2] g * g⁻¹ → π g = g ^ p →
      g ^ (p ^ 4 - p ^ 2 + 1) = 1 ∧
      g ^ (p ^ 6 + 1) = 1 ∧
      (∀ c0 c1 c2 c3 c4 c5 : ℤ,
        g ^ (c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5) =
          g ^ (c0 - c4) * (π g) ^ (c1 - c5) * (π^[2] g) ^ (c2 + c4) * (π^[3] g) ^ (c3 + c5))) ∧
    (∀ a b : K6, a ^ 2 - v * b ^ 2 = 1 →
      k12Mul v (a, b) (a, -b) = (1, 0) ∧
      k12Mul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b) ∧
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
  have hiter_zpow : ∀ (k : ℕ) (u : M) (n : ℤ), π^[k] (u ^ n) = (π^[k] u) ^ n := by
    intro k
    induction k with
    | zero => intro u n; rfl
    | succ k ih => intro u n; simp only [Function.iterate_succ_apply', ih, map_zpow]
  have hpow_g : ∀ (g : M) (p : ℤ), π g = g ^ p → ∀ k : ℕ, π^[k] g = g ^ (p ^ k) := by
    intro g p hpg k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_zpow, hpg, ← zpow_mul, pow_succ, mul_comm p (p ^ k)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    set y := π^[6] x * x⁻¹
    have hy6 : π^[6] y = y⁻¹ := by
      dsimp only [y]
      rw [hiter_mul, hiter_inv, hiter_add, show 6 + 6 = 12 by decide, hπ12 x, mul_inv_rev, inv_inv, mul_comm]
    constructor
    · rw [hiter_mul, hy6, hiter_add, show 6 + 2 = 2 + 6 by decide, ← hiter_add, hy6, hiter_inv]
      exact (mul_inv y (π^[2] y)).symm
    · have h4 : π^[4] (y * π^[2] y) = π^[4] y * y⁻¹ := by
        rw [hiter_mul, hiter_add, show 4 + 2 = 6 by decide, hy6]
      have h2 : π^[2] (y * π^[2] y) = π^[2] y * π^[4] y := by
        rw [hiter_mul, hiter_add, show 2 + 2 = 4 by decide]
      rw [h4, h2, mul_inv y (π^[2] y)]
      calc π^[4] y * y⁻¹ = (π^[2] y * (π^[2] y)⁻¹) * (π^[4] y * y⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = π^[2] y * π^[4] y * (y⁻¹ * (π^[2] y)⁻¹) := by ac_rfl
  · intro g h6 h4
    have h5 : π^[5] g = π^[3] g * (π g)⁻¹ := by
      have := congrArg π h4
      rw [map_mul, map_inv] at this
      have h1 : π (π^[4] g) = π^[5] g := by rw [← Function.iterate_succ_apply' π 4 g]
      have h2 : π (π^[2] g) = π^[3] g := by rw [← Function.iterate_succ_apply' π 2 g]
      rw [h1, h2] at this; exact this
    have h7 : π^[7] g = (π g)⁻¹ := by
      have := congrArg π h6
      rw [map_inv] at this
      have h1 : π (π^[6] g) = π^[7] g := by rw [← Function.iterate_succ_apply' π 6 g]
      rw [h1] at this; exact this
    have h8 : π^[8] g = (π^[2] g)⁻¹ := by
      have := congrArg (π^[2]) h6
      rw [hiter_add, show 2 + 6 = 8 by decide, hiter_inv] at this
      exact this
    have h10 : π^[10] g = g * (π^[2] g)⁻¹ := by
      have := congrArg (π^[6]) h4
      rw [hiter_add, show 6 + 4 = 10 by decide, hiter_mul, hiter_add, show 6 + 2 = 8 by decide,
          hiter_inv, h8, h6, inv_inv] at this
      rw [this, mul_comm]
    have h11 : π^[11] g = π g * (π^[3] g)⁻¹ := by
      have := congrArg π h10
      rw [map_mul, map_inv] at this
      have h1 : π (π^[10] g) = π^[11] g := by rw [← Function.iterate_succ_apply' π 10 g]
      have h2 : π (π^[2] g) = π^[3] g := by rw [← Function.iterate_succ_apply' π 2 g]
      rw [h1, h2] at this; exact this
    exact ⟨h5, h7, h8, h10, h11⟩
  · intro g p h6 h4 hpg
    have hk := hpow_g g p hpg
    have hphi : g ^ (p ^ 4 - p ^ 2 + 1) = 1 := by
      have h1 : g ^ (p ^ 4) = g ^ (p ^ 2) * g⁻¹ := by rw [← hk 4, ← hk 2]; exact h4
      calc g ^ (p ^ 4 - p ^ 2 + 1) = g ^ (p ^ 4) * (g ^ (p ^ 2))⁻¹ * g := by
              rw [zpow_add, zpow_sub, zpow_one]
        _ = (g ^ (p ^ 2) * g⁻¹) * (g ^ (p ^ 2))⁻¹ * g := by rw [h1]
        _ = (g ^ (p ^ 2) * (g ^ (p ^ 2))⁻¹) * (g⁻¹ * g) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
    have hunit : g ^ (p ^ 6 + 1) = 1 := by
      have h1 : g ^ (p ^ 6) = g⁻¹ := by rw [← hk 6]; exact h6
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, hunit, ?_⟩
    intro c0 c1 c2 c3 c4 c5
    rw [hpg, hk 2, hk 3]
    simp only [← zpow_mul, ← zpow_add]
    have hexp :
        c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 =
        ((c0 - c4) + p * (c1 - c5) + p ^ 2 * (c2 + c4) + p ^ 3 * (c3 + c5)) +
        (c4 + c5 * p) * (p ^ 4 - p ^ 2 + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]
  · intro a b hab
    have hvb : v * b ^ 2 = a ^ 2 - 1 := by
      calc v * b ^ 2 = a ^ 2 - (a ^ 2 - v * b ^ 2) := by ring
        _ = a ^ 2 - 1 := by rw [hab]
    refine ⟨?_, ?_, ?_⟩
    · unfold k12Mul; apply Prod.ext
      · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
          _ = 1 := hab
      · ring
    · unfold k12Mul; apply Prod.ext
      · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
          _ = a ^ 2 + (a ^ 2 - 1) := by rw [hvb]
          _ = 2 * a ^ 2 - 1 := by ring
      · ring
    · calc (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2
          = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (v * b ^ 2) := by ring
        _ = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (a ^ 2 - 1) := by rw [hvb]
        _ = 1 := by ring

end B59H_2
