import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Tactic.Ring

namespace B62H_2

/-- Universal Odd `j = 0` `F_{p^(3*m)}` (ALL `m : ℕ` — covering `BLS3`, `BLS9`, `BLS15`, `BLS21`, `BLS27`, ...)
    Cubic-Cyclotomic Torus Easy-Part Projection, Arbitrary-Shift Higher Frobenius Law & `2m`-D GLV Folding. -/
theorem universal_odd_fp3m_cyclotomic_frobenius_glv
    {M : Type*} [CommGroup M] (m : ℕ) (π : M →* M) (hπ3m : ∀ x : M, π^[3 * m] x = x) :
    (∀ x : M,
      let g := π^[m] x * x⁻¹
      g * π^[m] g * π^[2 * m] g = 1 ∧ π^[2 * m] g = (g * π^[m] g)⁻¹) ∧
    (∀ g : M, g * π^[m] g * π^[2 * m] g = 1 →
      ∀ j : ℕ, π^[2 * m + j] g = (π^[j] g * π^[m + j] g)⁻¹) ∧
    (∀ (g : M) (p : ℤ), g * π^[m] g * π^[2 * m] g = 1 → π g = g ^ p →
      g ^ (p ^ (2 * m) + p ^ m + 1) = 1 ∧
      (∀ A B C : ℤ, g ^ (A + B * p ^ m + C * p ^ (2 * m)) = g ^ (A - C) * (π^[m] g) ^ (B - C))) := by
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
  have hiter_one : ∀ (k : ℕ), π^[k] (1 : M) = 1 := by
    intro k
    induction k with
    | zero => rfl
    | succ k ih => simp only [Function.iterate_succ_apply', ih, map_one]
  have hpow_g : ∀ (g : M) (p : ℤ), π g = g ^ p → ∀ k : ℕ, π^[k] g = g ^ (p ^ k) := by
    intro g p hpg k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_zpow, hpg, ← zpow_mul, pow_succ, mul_comm p (p ^ k)]
  refine ⟨?_, ?_, ?_⟩
  · intro x
    dsimp only
    set g := π^[m] x * x⁻¹
    have hprod : g * π^[m] g * π^[2 * m] g = 1 := by
      dsimp only [g]
      rw [hiter_mul, hiter_inv, hiter_add, show m + m = 2 * m by omega]
      rw [hiter_mul, hiter_inv, hiter_add, show 2 * m + m = 3 * m by omega, hπ3m x]
      calc (π^[m] x * x⁻¹) * (π^[2 * m] x * (π^[m] x)⁻¹) * (x * (π^[2 * m] x)⁻¹)
          = (x * x⁻¹) * (π^[m] x * (π^[m] x)⁻¹) * (π^[2 * m] x * (π^[2 * m] x)⁻¹) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, mul_inv_cancel, mul_inv_cancel, one_mul, one_mul]
    exact ⟨hprod, eq_inv_of_mul_eq_one_right hprod⟩
  · intro g hg j
    have hj := congrArg (π^[j]) hg
    rw [hiter_one, hiter_mul, hiter_mul, hiter_add, hiter_add,
        show j + m = m + j by omega, show j + 2 * m = 2 * m + j by omega] at hj
    exact eq_inv_of_mul_eq_one_right hj
  · intro g p hg hpg
    have hk := hpow_g g p hpg
    have hphi : g ^ (p ^ (2 * m) + p ^ m + 1) = 1 := by
      rw [zpow_add, zpow_add, zpow_one, ← hk (2 * m), ← hk m]
      calc π^[2 * m] g * π^[m] g * g = g * π^[m] g * π^[2 * m] g := by ac_rfl
        _ = 1 := hg
    refine ⟨hphi, ?_⟩
    intro A B C
    rw [hk m, ← zpow_mul, ← zpow_add]
    have hexp : A + B * p ^ m + C * p ^ (2 * m) =
        ((A - C) + p ^ m * (B - C)) + C * (p ^ (2 * m) + p ^ m + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]

end B62H_2
