import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B63H_1

/-- Grand Unified `j = 0` `F_{p^(6*m)}` (ALL `m : ℕ` — covering `BW6/BLS6`, `BLS12`, `BN`, `KSS18`, `BLS24`,
    `KSS36`, `BLS48`, ...) Cyclotomic Torus `G_{Φ_{6m}}` Projection, 6-Phase Shift Table & Universal `2m`-D GLV. -/
theorem grand_unified_j0_fp6m_cyclotomic_torus_glv
    {M : Type*} [CommGroup M] (m : ℕ) (π : M →* M) (hπ6m : ∀ x : M, π^[6 * m] x = x) :
    (∀ x : M,
      let y := π^[3 * m] x * x⁻¹
      let g := y * π^[m] y
      π^[3 * m] g = g⁻¹ ∧ π^[2 * m] g = π^[m] g * g⁻¹) ∧
    (∀ g : M, π^[3 * m] g = g⁻¹ → π^[2 * m] g = π^[m] g * g⁻¹ →
      ∀ j : ℕ,
        π^[2 * m + j] g = π^[m + j] g * (π^[j] g)⁻¹ ∧
        π^[3 * m + j] g = (π^[j] g)⁻¹ ∧
        π^[4 * m + j] g = (π^[m + j] g)⁻¹ ∧
        π^[5 * m + j] g = π^[j] g * (π^[m + j] g)⁻¹ ∧
        π^[6 * m + j] g = π^[j] g) ∧
    (∀ (g : M) (p : ℤ), π^[3 * m] g = g⁻¹ → π^[2 * m] g = π^[m] g * g⁻¹ → π g = g ^ p →
      g ^ (p ^ (2 * m) - p ^ m + 1) = 1 ∧
      g ^ (p ^ (3 * m) + 1) = 1 ∧
      (∀ A B C : ℤ, g ^ (A + B * p ^ m + C * p ^ (2 * m)) = g ^ (A - C) * (π^[m] g) ^ (B + C))) := by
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
  have hiter_add : ∀ (a b : ℕ) (u : M), π^[a] (π^[b] u) = π^[a + b] u := fun a b u => by
    rw [← Function.comp_apply (f := π^[a]), ← Function.iterate_add]
  have hpow_g : ∀ (g : M) (p : ℤ), π g = g ^ p → ∀ k : ℕ, π^[k] g = g ^ (p ^ k) := by
    intro g p hpg k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_zpow, hpg, ← zpow_mul, pow_succ, mul_comm p (p ^ k)]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    dsimp only
    set y := π^[3 * m] x * x⁻¹
    have hy3 : π^[3 * m] y = y⁻¹ := by
      dsimp only [y]
      rw [hiter_mul, hiter_inv, hiter_add, show 3 * m + 3 * m = 6 * m by omega, hπ6m x,
          mul_inv_rev, inv_inv, mul_comm]
    constructor
    · have h3m : π^[3 * m] (π^[m] y) = (π^[m] y)⁻¹ := by
        rw [hiter_add, show 3 * m + m = m + 3 * m by omega, ← hiter_add, hy3, hiter_inv]
      rw [hiter_mul, hy3, h3m]
      exact (mul_inv y (π^[m] y)).symm
    · have h2m : π^[2 * m] (y * π^[m] y) = π^[2 * m] y * y⁻¹ := by
        rw [hiter_mul, hiter_add, show 2 * m + m = 3 * m by omega, hy3]
      have h1m : π^[m] (y * π^[m] y) = π^[m] y * π^[2 * m] y := by
        rw [hiter_mul, hiter_add, show m + m = 2 * m by omega]
      rw [h2m, h1m, mul_inv y (π^[m] y)]
      calc π^[2 * m] y * y⁻¹
          = (π^[m] y * (π^[m] y)⁻¹) * (π^[2 * m] y * y⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = π^[m] y * π^[2 * m] y * (y⁻¹ * (π^[m] y)⁻¹) := by ac_rfl
  · intro g h3 h2 j
    have h2j : π^[2 * m + j] g = π^[m + j] g * (π^[j] g)⁻¹ := by
      have := congrArg (π^[j]) h2
      rw [hiter_add, hiter_mul, hiter_add, hiter_inv,
          show j + 2 * m = 2 * m + j by omega, show j + m = m + j by omega] at this
      exact this
    have h3j : π^[3 * m + j] g = (π^[j] g)⁻¹ := by
      have := congrArg (π^[j]) h3
      rw [hiter_add, hiter_inv, show j + 3 * m = 3 * m + j by omega] at this
      exact this
    have h4j : π^[4 * m + j] g = (π^[m + j] g)⁻¹ := by
      have := congrArg (π^[m + j]) h3
      rw [hiter_add, hiter_inv, show m + j + 3 * m = 4 * m + j by omega] at this
      exact this
    have h5j : π^[5 * m + j] g = π^[j] g * (π^[m + j] g)⁻¹ := by
      have := congrArg (π^[3 * m + j]) h2
      rw [hiter_add, hiter_mul, hiter_add, hiter_inv,
          show 3 * m + j + 2 * m = 5 * m + j by omega,
          show 3 * m + j + m = 4 * m + j by omega, h4j, h3j, inv_inv] at this
      rw [this, mul_comm]
    have h6j : π^[6 * m + j] g = π^[j] g := by
      rw [show 6 * m + j = j + 6 * m by omega, ← hiter_add, hπ6m g]
    exact ⟨h2j, h3j, h4j, h5j, h6j⟩
  · intro g p h3 h2 hpg
    have hk := hpow_g g p hpg
    have hphi : g ^ (p ^ (2 * m) - p ^ m + 1) = 1 := by
      have h1 : g ^ (p ^ (2 * m)) = g ^ (p ^ m) * g⁻¹ := by rw [← hk (2 * m), ← hk m]; exact h2
      calc g ^ (p ^ (2 * m) - p ^ m + 1)
          = g ^ (p ^ (2 * m)) * (g ^ (p ^ m))⁻¹ * g := by rw [zpow_add, zpow_sub, zpow_one]
        _ = (g ^ (p ^ m) * g⁻¹) * (g ^ (p ^ m))⁻¹ * g := by rw [h1]
        _ = (g ^ (p ^ m) * (g ^ (p ^ m))⁻¹) * (g⁻¹ * g) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
    have hunit : g ^ (p ^ (3 * m) + 1) = 1 := by
      have h1 : g ^ (p ^ (3 * m)) = g⁻¹ := by rw [← hk (3 * m)]; exact h3
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, hunit, ?_⟩
    intro A B C
    rw [hk m, ← zpow_mul, ← zpow_add]
    have hexp : A + B * p ^ m + C * p ^ (2 * m) =
        ((A - C) + p ^ m * (B + C)) + C * (p ^ (2 * m) - p ^ m + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]

end B63H_1
