import Mathlib

/-!
# T-7908 (J0-BW6-K6.3 / R907): Lean 4 Formalization of Cocks-Pinch `k = 6`
# `j = 0` Construction & `𝔽_{p^6}` Unitary Cyclotomic Final Exponentiation

Standalone sorry-free Lean 4 + Mathlib formalization (zero custom axioms,
zero `native_decide`, `#` commands, or syntax extensions) proving:
1. `cocks_pinch_z6_trace`: if `z6^2 - z6 + 1 = 0` and `t = z6 + 1`, then
   `t^2 - 3*t + 3 = 0`, `(2*z6 - 1)^2 = -3`, and `(2*t - 3)^2 = -3`.
2. `cocks_pinch_cornacchia_div`: given odd `r`, `r ∣ (z6^2 - z6 + 1)`,
   `r ∣ (t - 1 - z6)`, `r ∣ ((2*z6 - 1)*v - (t - 2))`, and `4*p = t^2 + 3*v^2`,
   proves `r ∣ (p + 1 - t)`, `r ∣ (t^2 - 3*t + 3)`, and `r ∣ (p^2 - p + 1)`.
3. `final_exp_nat_factorization`: for every `p ≥ 1`,
   `p^6 - 1 = (p^3 - 1) * (p + 1) * (p^2 - p + 1)` and
   `(p^3 - 1) * (p + 1) * (p^3 + 1) = (p^6 - 1) * (p + 1)`.
4. `final_exp_unitary_cyclotomic_group`: in any `CommGroup G` with
   `f ^ (p^6 - 1) = 1`, setting `g = f ^ ((p^3 - 1) * (p + 1))` proves
   `g ^ (p^3) = g⁻¹`, `g ^ (p^2 - p + 1) = 1`, and for `p^2 - p + 1 = r * m`,
   `h = g ^ m` satisfies `h ^ r = 1`.
5. `final_exp_fp6_field`: direct instantiation over any finite field `K`
   with `Fintype.card K = p ^ 6` and any nonzero `f : K` (`f ≠ 0`), proving
   `g ^ (p^3) = g⁻¹`, `g ^ (p^2 - p + 1) = 1`, and `h ^ r = 1`.
-/

namespace CocksPinchFinalExp

/-- **Cocks-Pinch `k = 6` trace & `√(-3)` algebra**: over any `CommRing R`,
a primitive 6th root `z6^2 - z6 + 1 = 0` with `t = z6 + 1` satisfies
`t^2 - 3*t + 3 = 0`, `(2*z6 - 1)^2 = -3`, and `(2*t - 3)^2 = -3`. -/
theorem cocks_pinch_z6_trace {R : Type*} [CommRing R] {z6 t : R}
    (hz : z6 ^ 2 - z6 + 1 = 0) (ht : t = z6 + 1) :
    t ^ 2 - 3 * t + 3 = 0 ∧ (2 * z6 - 1) ^ 2 = -3 ∧ (2 * t - 3) ^ 2 = -3 := by
  refine ⟨?_, ?_, ?_⟩
  · subst ht; linear_combination hz
  · linear_combination 4 * hz
  · subst ht; linear_combination 4 * hz

/-- **Cocks-Pinch `k = 6` Cornacchia divisibility**: for odd `r` (i.e. `IsCoprime r 4`),
if `r ∣ (z6^2 - z6 + 1)`, `r ∣ (t - 1 - z6)`, `r ∣ ((2*z6 - 1)*v - (t - 2))`,
and `4*p = t^2 + 3*v^2`, then `r ∣ (p + 1 - t)`, `r ∣ (t^2 - 3*t + 3)`, and
`r ∣ (p^2 - p + 1)`. -/
theorem cocks_pinch_cornacchia_div {r p t v z6 : ℤ}
    (hcop4 : IsCoprime r 4)
    (hz : r ∣ (z6 ^ 2 - z6 + 1))
    (ht : r ∣ (t - 1 - z6))
    (hv : r ∣ ((2 * z6 - 1) * v - (t - 2)))
    (hc : 4 * p = t ^ 2 + 3 * v ^ 2) :
    r ∣ (p + 1 - t) ∧ r ∣ (t ^ 2 - 3 * t + 3) ∧ r ∣ (p ^ 2 - p + 1) := by
  have htr : r ∣ (t ^ 2 - 3 * t + 3) := by
    have hpoly : t ^ 2 - 3 * t + 3 =
        (z6 ^ 2 - z6 + 1) + (t - 1 - z6) * (t + z6 - 2) := by ring
    rw [hpoly]
    exact dvd_add hz (dvd_mul_of_dvd_left ht _)
  have h4ord : r ∣ 4 * (p + 1 - t) := by
    have hnorm : 4 * (p + 1 - t) = (t - 2) ^ 2 + 3 * v ^ 2 := by linear_combination hc
    have hpoly : (t - 2) ^ 2 + 3 * v ^ 2 =
        4 * v ^ 2 * (z6 ^ 2 - z6 + 1) -
        ((2 * z6 - 1) * v - (t - 2)) * ((2 * z6 - 1) * v + (t - 2)) := by ring
    rw [hnorm, hpoly]
    exact dvd_sub (dvd_mul_of_dvd_right hz _) (dvd_mul_of_dvd_left hv _)
  have hord : r ∣ (p + 1 - t) := hcop4.dvd_of_dvd_mul_left h4ord
  have hphi : r ∣ (p ^ 2 - p + 1) := by
    have hpoly : p ^ 2 - p + 1 =
        (t ^ 2 - 3 * t + 3) + (p + 1 - t) * (p + t - 2) := by ring
    rw [hpoly]
    exact dvd_add htr (dvd_mul_of_dvd_left hord _)
  exact ⟨hord, htr, hphi⟩

/-- Exact `ℕ` final-exponentiation factorizations for `p ≥ 1`. -/
theorem final_exp_nat_factorization {p : ℕ} (hp : 1 ≤ p) :
    p ^ 6 - 1 = (p ^ 3 - 1) * (p + 1) * (p ^ 2 - p + 1) ∧
    (p ^ 3 - 1) * (p + 1) * (p ^ 3 + 1) = (p ^ 6 - 1) * (p + 1) := by
  have hp1 : 1 ≤ p ^ 3 := Nat.one_le_pow 3 p (by omega)
  have hp2 : p ≤ p ^ 2 := by nlinarith
  have hp6 : 1 ≤ p ^ 6 := Nat.one_le_pow 6 p (by omega)
  constructor <;> zify [hp1, hp2, hp6] <;> ring

/-- **Abstract `CommGroup` final-exponentiation theorem**: if `f ^ (p^6 - 1) = 1`
in a commutative group `G` (`p ≥ 1`), then `g = f ^ ((p^3 - 1) * (p + 1))`
satisfies:
1. Unitary Frobenius inversion: `g ^ (p^3) = g⁻¹`;
2. Cyclotomic subgroup membership: `g ^ (p^2 - p + 1) = 1`;
3. `r`-torsion projection: whenever `p^2 - p + 1 = r * m`, `(g ^ m) ^ r = 1`. -/
theorem final_exp_unitary_cyclotomic_group {G : Type*} [CommGroup G]
    {p r m : ℕ} (hp : 1 ≤ p) (hrm : p ^ 2 - p + 1 = r * m)
    {f : G} (hf : f ^ (p ^ 6 - 1) = 1) :
    let g := f ^ ((p ^ 3 - 1) * (p + 1))
    g ^ (p ^ 3) = g⁻¹ ∧ g ^ (p ^ 2 - p + 1) = 1 ∧ (g ^ m) ^ r = 1 := by
  have ⟨hfac, hunit⟩ := final_exp_nat_factorization hp
  dsimp only
  refine ⟨?_, ?_, ?_⟩
  · apply eq_inv_of_mul_eq_one_left
    calc (f ^ ((p ^ 3 - 1) * (p + 1))) ^ (p ^ 3) * f ^ ((p ^ 3 - 1) * (p + 1))
        = (f ^ ((p ^ 3 - 1) * (p + 1))) ^ (p ^ 3 + 1) := (pow_succ _ (p ^ 3)).symm
      _ = f ^ ((p ^ 3 - 1) * (p + 1) * (p ^ 3 + 1)) := by rw [← pow_mul]
      _ = f ^ ((p ^ 6 - 1) * (p + 1)) := by rw [hunit]
      _ = (f ^ (p ^ 6 - 1)) ^ (p + 1) := by rw [pow_mul]
      _ = 1 ^ (p + 1) := by rw [hf]
      _ = 1 := one_pow _
  · calc (f ^ ((p ^ 3 - 1) * (p + 1))) ^ (p ^ 2 - p + 1)
        = f ^ ((p ^ 3 - 1) * (p + 1) * (p ^ 2 - p + 1)) := by rw [← pow_mul]
      _ = f ^ (p ^ 6 - 1) := by rw [← hfac]
      _ = 1 := hf
  · calc ((f ^ ((p ^ 3 - 1) * (p + 1))) ^ m) ^ r
        = (f ^ ((p ^ 3 - 1) * (p + 1))) ^ (m * r) := by rw [← pow_mul]
      _ = (f ^ ((p ^ 3 - 1) * (p + 1))) ^ (p ^ 2 - p + 1) := by rw [mul_comm m r, ← hrm]
      _ = f ^ ((p ^ 3 - 1) * (p + 1) * (p ^ 2 - p + 1)) := by rw [← pow_mul]
      _ = f ^ (p ^ 6 - 1) := by rw [← hfac]
      _ = 1 := hf

/-- **`𝔽_{p^6}` finite-field final-exponentiation theorem**: over any finite
field `K` of cardinality `p^6` (`p ≥ 1`), for every `f : K` with `f ≠ 0`,
`g = f ^ ((p^3 - 1) * (p + 1))` satisfies `g ^ (p^3) = g⁻¹`,
`g ^ (p^2 - p + 1) = 1`, and for `p^2 - p + 1 = r * m`, `(g ^ m) ^ r = 1`. -/
theorem final_exp_fp6_field {K : Type*} [Field K] [Fintype K]
    {p r m : ℕ} (hp : 1 ≤ p) (hcard : Fintype.card K = p ^ 6)
    (hrm : p ^ 2 - p + 1 = r * m) {f : K} (hf0 : f ≠ 0) :
    let g := f ^ ((p ^ 3 - 1) * (p + 1))
    g ^ (p ^ 3) = g⁻¹ ∧ g ^ (p ^ 2 - p + 1) = 1 ∧ (g ^ m) ^ r = 1 := by
  have hf_fermat : f ^ (p ^ 6 - 1) = 1 := by
    rw [← hcard]
    exact FiniteField.pow_card_sub_one_eq_one f hf0
  let u : Kˣ := Units.mk0 f hf0
  have hu : u ^ (p ^ 6 - 1) = 1 := by
    ext
    simpa [u] using hf_fermat
  have hgrp := final_exp_unitary_cyclotomic_group hp hrm hu
  dsimp only at hgrp ⊢
  refine ⟨?_, ?_, ?_⟩
  · have h1 := congrArg (fun x : Kˣ => (x : K)) hgrp.1
    simpa [u] using h1
  · have h2 := congrArg (fun x : Kˣ => (x : K)) hgrp.2.1
    simpa [u] using h2
  · have h3 := congrArg (fun x : Kˣ => (x : K)) hgrp.2.2
    simpa [u] using h3

end CocksPinchFinalExp
