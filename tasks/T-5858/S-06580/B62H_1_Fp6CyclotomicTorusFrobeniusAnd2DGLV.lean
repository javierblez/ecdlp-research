import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B62H_1

def k6Mul {K3 : Type*} [CommRing K3] (v : K3) (x y : K3 × K3) : K3 × K3 :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

/-- Universal `j = 0` `F_{p^6}` Cyclotomic Torus `G_{Φ_6}` (`BW6-761` & `BLS6`) Explicit Frobenius `π_p` Action,
    Easy-Part Projection, 2D Frobenius-GLV Folding & Granger-Scott Unitary Squaring Theorem. -/
theorem fp6_cyclotomic_torus_frobenius_and_2d_glv
    {M : Type*} [CommGroup M] (π : M →* M) (hπ6 : ∀ x : M, π^[6] x = x)
    {K3 : Type*} [CommRing K3] (v : K3) :
    (∀ x : M,
      let y := π^[3] x * x⁻¹
      let g := y * π y
      π^[3] g = g⁻¹ ∧ π^[2] g = π g * g⁻¹) ∧
    (∀ g : M, π^[3] g = g⁻¹ → π^[2] g = π g * g⁻¹ →
      π^[4] g = (π g)⁻¹ ∧ π^[5] g = g * (π g)⁻¹ ∧ π^[6] g = g) ∧
    (∀ (g : M) (p : ℤ), π^[3] g = g⁻¹ → π^[2] g = π g * g⁻¹ → π g = g ^ p →
      g ^ (p ^ 2 - p + 1) = 1 ∧
      g ^ (p ^ 3 + 1) = 1 ∧
      (∀ c0 c1 c2 : ℤ, g ^ (c0 + c1 * p + c2 * p ^ 2) = g ^ (c0 - c2) * (π g) ^ (c1 + c2))) ∧
    (∀ a b : K3, a ^ 2 - v * b ^ 2 = 1 →
      k6Mul v (a, b) (a, -b) = (1, 0) ∧
      k6Mul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b) ∧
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
    set y := π^[3] x * x⁻¹
    have hy3 : π^[3] y = y⁻¹ := by
      dsimp only [y]
      rw [hiter_mul, hiter_inv, hiter_add, show 3 + 3 = 6 by decide, hπ6 x, mul_inv_rev, inv_inv, mul_comm]
    constructor
    · have h31 : π^[3] (π y) = (π y)⁻¹ := by
        have : π^[3] (π y) = π^[4] y := by rw [← Function.iterate_succ_apply π 3 y]
        rw [this, show (4 : ℕ) = 1 + 3 by decide, ← hiter_add, hy3, Function.iterate_one, map_inv]
      rw [hiter_mul, hy3, h31]
      exact (mul_inv y (π y)).symm
    · have h2 : π^[2] (y * π y) = π^[2] y * y⁻¹ := by
        have h21 : π^[2] (π y) = y⁻¹ := by
          rw [← Function.iterate_succ_apply π 2 y, hy3]
        rw [hiter_mul, h21]
      have h1 : π (y * π y) = π y * π^[2] y := by
        rw [map_mul]; congr 1
      rw [h2, h1, mul_inv y (π y)]
      calc π^[2] y * y⁻¹ = (π y * (π y)⁻¹) * (π^[2] y * y⁻¹) := by rw [mul_inv_cancel, one_mul]
        _ = π y * π^[2] y * (y⁻¹ * (π y)⁻¹) := by ac_rfl
  · intro g h3 h2
    have h4 : π^[4] g = (π g)⁻¹ := by
      have := congrArg π h3; rw [map_inv] at this
      have h1 : π (π^[3] g) = π^[4] g := by rw [← Function.iterate_succ_apply' π 3 g]
      rw [h1] at this; exact this
    have h5 : π^[5] g = g * (π g)⁻¹ := by
      have := congrArg (π^[3]) h2
      have h31 : π^[3] (π g) = π^[4] g := by rw [← Function.iterate_succ_apply π 3 g]
      rw [hiter_add, show 3 + 2 = 5 by decide, hiter_mul, h31, hiter_inv, h4, h3, inv_inv] at this
      rw [this, mul_comm]
    exact ⟨h4, h5, hπ6 g⟩
  · intro g p h3 h2 hpg
    have hk := hpow_g g p hpg
    have hphi : g ^ (p ^ 2 - p + 1) = 1 := by
      have h1 : g ^ (p ^ 2) = g ^ p * g⁻¹ := by rw [← hk 2, ← hpg]; exact h2
      calc g ^ (p ^ 2 - p + 1) = g ^ (p ^ 2) * (g ^ p)⁻¹ * g := by
              rw [zpow_add, zpow_sub, zpow_one]
        _ = (g ^ p * g⁻¹) * (g ^ p)⁻¹ * g := by rw [h1]
        _ = (g ^ p * (g ^ p)⁻¹) * (g⁻¹ * g) := by ac_rfl
        _ = 1 := by rw [mul_inv_cancel, inv_mul_cancel, mul_one]
    have hunit : g ^ (p ^ 3 + 1) = 1 := by
      have h1 : g ^ (p ^ 3) = g⁻¹ := by rw [← hk 3]; exact h3
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, hunit, ?_⟩
    intro c0 c1 c2
    rw [hpg, ← zpow_mul, ← zpow_add]
    have hexp : c0 + c1 * p + c2 * p ^ 2 = ((c0 - c2) + p * (c1 + c2)) + c2 * (p ^ 2 - p + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]
  · intro a b hab
    have hvb : v * b ^ 2 = a ^ 2 - 1 := by
      calc v * b ^ 2 = a ^ 2 - (a ^ 2 - v * b ^ 2) := by ring
        _ = a ^ 2 - 1 := by rw [hab]
    refine ⟨?_, ?_, ?_⟩
    · unfold k6Mul; apply Prod.ext
      · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
          _ = 1 := hab
      · ring
    · unfold k6Mul; apply Prod.ext
      · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
          _ = a ^ 2 + (a ^ 2 - 1) := by rw [hvb]
          _ = 2 * a ^ 2 - 1 := by ring
      · ring
    · calc (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2
          = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (v * b ^ 2) := by ring
        _ = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (a ^ 2 - 1) := by rw [hvb]
        _ = 1 := by ring

end B62H_1
