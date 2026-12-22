import Mathlib.Algebra.Group.Hom.Defs
import Mathlib.Algebra.Ring.Defs
import Mathlib.Tactic.Ring

namespace B61E_2

def quadMul {K : Type*} [CommRing K] (v : K) (x y : K × K) : K × K :=
  (x.1 * y.1 + v * x.2 * y.2, x.1 * y.2 + x.2 * y.1)

private theorem iter_mul {M : Type*} [CommGroup M] (π : M →* M) :
    ∀ (k : ℕ) (u w : M), π^[k] (u * w) = π^[k] u * π^[k] w := by
  intro k
  induction k with
  | zero => intro u w; rfl
  | succ k ih => intro u w; simp only [Function.iterate_succ_apply', ih, map_mul]

private theorem iter_inv {M : Type*} [CommGroup M] (π : M →* M) :
    ∀ (k : ℕ) (u : M), π^[k] u⁻¹ = (π^[k] u)⁻¹ := by
  intro k
  induction k with
  | zero => intro u; rfl
  | succ k ih => intro u; simp only [Function.iterate_succ_apply', ih, map_inv]

private theorem iter_add {M : Type*} [CommGroup M] (π : M →* M) (m n : ℕ) (u : M) :
    π^[m] (π^[n] u) = π^[m + n] u := by
  rw [← Function.comp_apply (f := π^[m]), ← Function.iterate_add]

private theorem iter_pow_g {M : Type*} [CommGroup M] (π : M →* M) (g : M) (p : ℤ)
    (hpg : π g = g ^ p) : ∀ k : ℕ, π^[k] g = g ^ (p ^ k) := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply', ih, map_zpow, hpg, ← zpow_mul, pow_succ, mul_comm p (p ^ k)]

/-- Universal `j = 1728` `F_{p^8}` (`G_{Φ_8}`, KSS8/BLS8) & `F_{p^16}` (`G_{Φ_16}`, KSS16/BLS16)
    Cyclotomic Tori Easy-Part Projection, 4D/8D Frobenius-GLV Folding & Granger-Scott Unitary Squaring. -/
theorem fp8_and_fp16_cyclotomic_tori_frobenius_glv
    {M8 M16 : Type*} [CommGroup M8] [CommGroup M16]
    (π8 : M8 →* M8) (h8 : ∀ x : M8, π8^[8] x = x)
    (π16 : M16 →* M16) (h16 : ∀ x : M16, π16^[16] x = x)
    {K : Type*} [CommRing K] (v : K) :
    (∀ x : M8, π8^[4] (π8^[4] x * x⁻¹) = (π8^[4] x * x⁻¹)⁻¹) ∧
    (∀ (g : M8) (p : ℤ), π8^[4] g = g⁻¹ → π8 g = g ^ p →
      g ^ (p ^ 4 + 1) = 1 ∧
      (∀ c0 c1 c2 c3 c4 c5 c6 c7 : ℤ,
        g ^ (c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 + c6 * p ^ 6 + c7 * p ^ 7) =
          g ^ (c0 - c4) * (π8 g) ^ (c1 - c5) * (π8^[2] g) ^ (c2 - c6) * (π8^[3] g) ^ (c3 - c7))) ∧
    (∀ x : M16, π16^[8] (π16^[8] x * x⁻¹) = (π16^[8] x * x⁻¹)⁻¹) ∧
    (∀ (g : M16) (p : ℤ), π16^[8] g = g⁻¹ → π16 g = g ^ p →
      g ^ (p ^ 8 + 1) = 1 ∧
      (∀ c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15 : ℤ,
        g ^ (c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 + c6 * p ^ 6 + c7 * p ^ 7 +
             c8 * p ^ 8 + c9 * p ^ 9 + c10 * p ^ 10 + c11 * p ^ 11 + c12 * p ^ 12 + c13 * p ^ 13 + c14 * p ^ 14 + c15 * p ^ 15) =
          g ^ (c0 - c8) * (π16 g) ^ (c1 - c9) * (π16^[2] g) ^ (c2 - c10) * (π16^[3] g) ^ (c3 - c11) *
          (π16^[4] g) ^ (c4 - c12) * (π16^[5] g) ^ (c5 - c13) * (π16^[6] g) ^ (c6 - c14) * (π16^[7] g) ^ (c7 - c15))) ∧
    (∀ a b : K, a ^ 2 - v * b ^ 2 = 1 →
      quadMul v (a, b) (a, -b) = (1, 0) ∧
      quadMul v (a, b) (a, b) = (2 * a ^ 2 - 1, 2 * a * b) ∧
      (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2 = 1) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro x
    rw [iter_mul, iter_inv, iter_add, show 4 + 4 = 8 by decide, h8 x, mul_inv_rev, inv_inv, mul_comm]
  · intro g p hg4 hpg
    have hk := iter_pow_g π8 g p hpg
    have hphi : g ^ (p ^ 4 + 1) = 1 := by
      have h1 : g ^ (p ^ 4) = g⁻¹ := by rw [← hk 4]; exact hg4
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, ?_⟩
    intro c0 c1 c2 c3 c4 c5 c6 c7
    rw [hpg, hk 2, hk 3]
    simp only [← zpow_mul, ← zpow_add]
    have hexp :
        c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 + c6 * p ^ 6 + c7 * p ^ 7 =
        ((c0 - c4) + p * (c1 - c5) + p ^ 2 * (c2 - c6) + p ^ 3 * (c3 - c7)) +
        (c4 + c5 * p + c6 * p ^ 2 + c7 * p ^ 3) * (p ^ 4 + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]
  · intro x
    rw [iter_mul, iter_inv, iter_add, show 8 + 8 = 16 by decide, h16 x, mul_inv_rev, inv_inv, mul_comm]
  · intro g p hg8 hpg
    have hk := iter_pow_g π16 g p hpg
    have hphi : g ^ (p ^ 8 + 1) = 1 := by
      have h1 : g ^ (p ^ 8) = g⁻¹ := by rw [← hk 8]; exact hg8
      rw [zpow_add, zpow_one, h1, inv_mul_cancel]
    refine ⟨hphi, ?_⟩
    intro c0 c1 c2 c3 c4 c5 c6 c7 c8 c9 c10 c11 c12 c13 c14 c15
    rw [hpg, hk 2, hk 3, hk 4, hk 5, hk 6, hk 7]
    simp only [← zpow_mul, ← zpow_add]
    have hexp :
        c0 + c1 * p + c2 * p ^ 2 + c3 * p ^ 3 + c4 * p ^ 4 + c5 * p ^ 5 + c6 * p ^ 6 + c7 * p ^ 7 +
        c8 * p ^ 8 + c9 * p ^ 9 + c10 * p ^ 10 + c11 * p ^ 11 + c12 * p ^ 12 + c13 * p ^ 13 + c14 * p ^ 14 + c15 * p ^ 15 =
        ((c0 - c8) + p * (c1 - c9) + p ^ 2 * (c2 - c10) + p ^ 3 * (c3 - c11) +
         p ^ 4 * (c4 - c12) + p ^ 5 * (c5 - c13) + p ^ 6 * (c6 - c14) + p ^ 7 * (c7 - c15)) +
        (c8 + c9 * p + c10 * p ^ 2 + c11 * p ^ 3 + c12 * p ^ 4 + c13 * p ^ 5 + c14 * p ^ 6 + c15 * p ^ 7) * (p ^ 8 + 1) := by ring
    rw [hexp, zpow_add, zpow_mul', hphi, one_zpow, mul_one]
  · intro a b hab
    have hvb : v * b ^ 2 = a ^ 2 - 1 := by
      calc v * b ^ 2 = a ^ 2 - (a ^ 2 - v * b ^ 2) := by ring
        _ = a ^ 2 - 1 := by rw [hab]
    refine ⟨?_, ?_, ?_⟩
    · unfold quadMul; apply Prod.ext
      · calc a * a + v * b * -b = a ^ 2 - v * b ^ 2 := by ring
          _ = 1 := hab
      · ring
    · unfold quadMul; apply Prod.ext
      · calc a * a + v * b * b = a ^ 2 + v * b ^ 2 := by ring
          _ = a ^ 2 + (a ^ 2 - 1) := by rw [hvb]
          _ = 2 * a ^ 2 - 1 := by ring
      · ring
    · calc (2 * a ^ 2 - 1) ^ 2 - v * (2 * a * b) ^ 2
          = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (v * b ^ 2) := by ring
        _ = 4 * a ^ 4 - 4 * a ^ 2 + 1 - 4 * a ^ 2 * (a ^ 2 - 1) := by rw [hvb]
        _ = 1 := by ring

end B61E_2
