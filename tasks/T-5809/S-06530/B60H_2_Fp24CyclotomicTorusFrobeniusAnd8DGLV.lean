import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B60H_2

def k24Mul {K12 : Type*} [CommRing K12] (v : K12) (x y : K12 × K12) : K12 × K12 :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Universal `j = 0` `F_{p^24}` Cyclotomic Torus `G_{Φ_24}` (covering `BLS24-315` & `BLS24-509`)
    Explicit Frobenius `π_p` Action, Easy-Part Projection, 8D GLV Folding & Granger-Scott Squaring. -/
theorem fp24_cyclotomic_torus_frobenius_and_8d_glv
    {M : Type*} [CommGroup M] (π : M →* M) (hπ24 : ∀ x : M, π^[24] x = x)
    {K12 : Type*} [CommRing K12] (v : K12) :
    (∀ x : M,
      let y := π^[12] x * x⁻¹
      let g := y * π^[4] y
      π^[12] g = g⁻¹ ∧ π^[8] g = π^[4] g * g⁻¹) ∧
    (∀ g : M, π^[12] g = g⁻¹ → π^[8] g = π^[4] g * g⁻¹ →
      π^[9] g = π^[5] g * (π g)⁻¹ ∧
      π^[10] g = π^[6] g * (π^[2] g)⁻¹ ∧
      π^[11] g = π^[7] g * (π^[3] g)⁻¹ ∧
      π^[16] g = (π^[4] g)⁻¹ ∧
      π^[20] g = g * (π^[4] g)⁻¹) ∧
    (∀ (g : M) (p : ℤ), π^[12] g = g⁻¹ → π^[8] g = π^[4] g * g⁻¹ → π g = g ^ p →
      g ^ (p ^ 8 - p ^ 4 + 1) = 1 ∧
      g ^ (p ^ 12 + 1) = 1 ∧
      (∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 : ℤ,
        g ^ (c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 +
             c6 * p ^ 6 + c7 * p ^ 7 + c8 * p ^ 8 + c9 * p ^ 9 + c10 * p ^ 10 + c11 * p ^ 11) =
          g ^ (c0 - c8) * (π g) ^ (c1 - c9) * (π^[2] g) ^ (c2 - c10) * (π^[3] g) ^ (c3 - c11) *
          (π^[4] g) ^ (c4 + c8) * (π^[5] g) ^ (c5 + c9) * (π^[6] g) ^ (c6 + c10) * (π^[7] g) ^ (c7 + c11))) ∧
    (∀ a b : K12, a ^ 2 - v * b ^ 2 = 1 →
      k24Mul v (a, b) (a, -b) = (1, 0) ∧
      k24Mul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b) ∧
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
    set y := π^[12] x * x⁻¹
    have hy12 : π^[12] y = y⁻¹ := by
      dsimp only [y]
      rw [hiter_mul, hiter_inv, hiter_add, show 12 + 12 = 24 by decide, hπ24 x, mul_inv_rev, inv_inv, mul_comm]
    constructor
    · rw [hiter_mul, hy12, hiter_add, show 12 + 4 = 4 + 12 by decide, ← hiter_add, hy12, hiter_inv]
      exact (mul_inv y (π^[4] y)).symm
    · have h8 : π^[8] (y * π^[4] y) = π^[8] y * y⁻¹ := by
        rw [hiter_mul, hiter_add, show 8 + 4 = 12 by decide, hy12]
      have h4 : π^[4] (y * π^[4] y) = π^[4] y * π^[8] y := by
        rw [hiter_mul, hiter_add, show 4 + 4 = 8 by decide]
      rw [h8, h4, mul_inv y (π^[4] y)]
      calc π^[8] y * y⁻¹ = (π^[4] y * (π^[4] y)⁻¹) * (π^[8] y * y⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = π^[4] y * π^[8] y * (y⁻¹ * (π^[4] y)⁻¹) := by ac_rfl
  · intro g h12 h8
    have h9 : π^[9] g = π^[5] g * (π g)⁻¹ := by
      have := congrArg π h8; rw [map_mul, map_inv] at this
      have h1 : π (π^[8] g) = π^[9] g := by rw [← Function.iterate_succ_apply' π 8 g]
      have h2 : π (π^[4] g) = π^[5] g := by rw [← Function.iterate_succ_apply' π 4 g]
      rw [h1, h2] at this; exact this
    have h10 : π^[10] g = π^[6] g * (π^[2] g)⁻¹ := by
      have := congrArg (π^[2]) h8
      rw [hiter_add, show 2 + 8 = 10 by decide, hiter_mul, hiter_add, show 2 + 4 = 6 by decide, hiter_inv] at this
      exact this
    have h11 : π^[11] g = π^[7] g * (π^[3] g)⁻¹ := by
      have := congrArg (π^[3]) h8
      rw [hiter_add, show 3 + 8 = 11 by decide, hiter_mul, hiter_add, show 3 + 4 = 7 by decide, hiter_inv] at this
      exact this
    have h16 : π^[16] g = (π^[4] g)⁻¹ := by
      have := congrArg (π^[4]) h12
      rw [hiter_add, show 4 + 12 = 16 by decide, hiter_inv] at this; exact this
    have h20 : π^[20] g = g * (π^[4] g)⁻¹ := by
      have := congrArg (π^[12]) h8
      rw [hiter_add, show 12 + 8 = 20 by decide, hiter_mul, hiter_add, show 12 + 4 = 16 by decide,
          hiter_inv, h16, h12, inv_inv] at this
      rw [this, mul_comm]
    exact ⟨h9, h10, h11, h16, h20⟩
  · intro g p h12 h8 hpg
    have hk := hpow_g g p hpg
    have hphi : g ^ (p ^ 8 - p ^ 4 + 1) = 1 := by
      have h1 : g ^ (p ^ 8) = g ^ (p ^ 4) * g⁻¹ := by rw [← hk 8, ← hk 4]; exact h8
      calc g ^ (p ^ 8 - p ^ 4 + 1) = g ^ (p ^ 8) * (g ^ (p ^ 4))⁻¹ * g := by
              rw [zpow_add, zpow_sub, zpow_one]
        _ = (g ^ (p ^ 4) * g⁻¹) * (g ^ (p ^ 4))⁻¹ * g := by rw [h1]
        _ = (g ^ (p ^ 4) * (g ^ (p ^ 4))⁻¹) * (g⁻¹ * g) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
    have hunit : g ^ (p ^ 12 + 1) = 1 := by
      have h1 : g ^ (p ^ 12) = g⁻¹ := by rw [← hk 12]; exact h12
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, hunit, ?_⟩
    intro c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11
    rw [hpg, hk 2, hk 3, hk 4, hk 5, hk 6, hk 7]
    simp only [← zpow_mul, ← zpow_add]
    have hexp :
        c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 +
        c6 * p ^ 6 + c7 * p ^ 7 + c8 * p ^ 8 + c9 * p ^ 9 + c10 * p ^ 10 + c11 * p ^ 11 =
        ((c0 - c8) + p * (c1 - c9) + p ^ 2 * (c2 - c10) + p ^ 3 * (c3 - c11) +
         p ^ 4 * (c4 + c8) + p ^ 5 * (c5 + c9) + p ^ 6 * (c6 + c10) + p ^ 7 * (c7 + c11)) +
        (c8 + c9 * p + c10 * p ^ 2 + c11 * p ^ 3) * (p ^ 8 - p ^ 4 + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]
  · intro a b hab
    have hvb : v * b ^ 2 = a ^ 2 - 1 := by
      calc v * b ^ 2 = a ^ 2 - (a ^ 2 - v * b ^ 2) := by ring
        _ = a ^ 2 - 1 := by rw [hab]
    refine ⟨?_, ?_, ?_⟩
    · unfold k24Mul; apply Prod.ext
      · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
          _ = 1 := hab
      · ring
    · unfold k24Mul; apply Prod.ext
      · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
          _ = a ^ 2 + (a ^ 2 - 1) := by rw [hvb]
          _ = 2 * a ^ 2 - 1 := by ring
      · ring
    · calc (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2
          = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (v * b ^ 2) := by ring
        _ = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (a ^ 2 - 1) := by rw [hvb]
        _ = 1 := by ring

end B60H_2
