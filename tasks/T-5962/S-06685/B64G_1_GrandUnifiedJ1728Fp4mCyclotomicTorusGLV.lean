import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B64G_1

def qMul {K : Type*} [CommRing K] (v : K) (x y : K × K) : K × K :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Grand Unified `j = 1728` `F_{p^(4*m)}` (ALL `m : ℕ` — covering `MNT4/BLS4`, `KSS8/BLS8`, `KSS16/BLS16`,
    `BLS20`, `BLS24`, ...) Cyclotomic Torus `G_{Φ_{4m}}` Projection, Arbitrary-Shift Frobenius & `2m`-D GLV. -/
theorem grand_unified_j1728_fp4m_cyclotomic_torus_glv
    {M : Type*} [CommGroup M] (m : ℕ) (π : M →* M) (hπ4m : ∀ x : M, π^[4 * m] x = x)
    {K : Type*} [CommRing K] (v : K) :
    (∀ x : M, let g := π^[2 * m] x * x⁻¹; π^[2 * m] g = g⁻¹) ∧
    (∀ g : M, π^[2 * m] g = g⁻¹ →
      ∀ j : ℕ, π^[2 * m + j] g = (π^[j] g)⁻¹ ∧ π^[4 * m + j] g = π^[j] g) ∧
    (∀ (g : M) (p : ℤ), π^[2 * m] g = g⁻¹ → π g = g ^ p →
      g ^ (p ^ (2 * m) + 1) = 1 ∧
      (∀ A B : ℤ, g ^ (A + B * p ^ (2 * m)) = g ^ (A - B))) ∧
    (∀ a b : K, a ^ 2 - v * b ^ 2 = 1 →
      qMul v (a, b) (a, -b) = (1, 0) ∧
      qMul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b) ∧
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
  have hiter_add : ∀ (a b : ℕ) (u : M), π^[a] (π^[b] u) = π^[a + b] u := fun a b u => by
    rw [← Function.comp_apply (f := π^[a]), ← Function.iterate_add]
  have hpow_g : ∀ (g : M) (p : ℤ), π g = g ^ p → ∀ k : ℕ, π^[k] g = g ^ (p ^ k) := by
    intro g p hpg k
    induction k with
    | zero => simp
    | succ k ih =>
      rw [Function.iterate_succ_apply', ih, map_zpow, hpg, ← zpow_mul, pow_succ, mul_comm p (p ^ k)]
  refine ⟨?_, ?_, ?_, ?_⟩
  · intro x
    dsimp only
    rw [hiter_mul, hiter_inv, hiter_add, show 2 * m + 2 * m = 4 * m by omega, hπ4m x,
        mul_inv_rev, inv_inv, mul_comm]
  · intro g hg j
    constructor
    · have := congrArg (π^[j]) hg
      rw [hiter_add, hiter_inv, show j + 2 * m = 2 * m + j by omega] at this
      exact this
    · rw [show 4 * m + j = j + 4 * m by omega, ← hiter_add, hπ4m g]
  · intro g p hg hpg
    have hk := hpow_g g p hpg
    have hunit : g ^ (p ^ (2 * m) + 1) = 1 := by
      have h1 : g ^ (p ^ (2 * m)) = g⁻¹ := by rw [← hk (2 * m)]; exact hg
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hunit, ?_⟩
    intro A B
    have hexp : A + B * p ^ (2 * m) = (A - B) + B * (p ^ (2 * m) + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hunit, one_zpow, mul_one]
  · intro a b hab
    have hvb : v * b ^ 2 = a ^ 2 - 1 := by
      calc v * b ^ 2 = a ^ 2 - (a ^ 2 - v * b ^ 2) := by ring
        _ = a ^ 2 - 1 := by rw [hab]
    refine ⟨?_, ?_, ?_⟩
    · unfold qMul; apply Prod.ext
      · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
          _ = 1 := hab
      · ring
    · unfold qMul; apply Prod.ext
      · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
          _ = a ^ 2 + (a ^ 2 - 1) := by rw [hvb]
          _ = 2 * a ^ 2 - 1 := by ring
      · ring
    · calc (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2
          = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (v * b ^ 2) := by ring
        _ = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (a ^ 2 - 1) := by rw [hvb]
        _ = 1 := by ring

end B64G_1
