import Mathlib

/-!
# R73.2: Pohlig-Hellman Subgroup Dominance, Prime-Power Upper Bounds,
#        Exponent-Sum Logarithmic Bound, and Prime-Order Immunity

For a finite cyclic group of order `N = ∏ i ∈ s, (p i) ^ (e i)` with distinct
prime factors `p i ≥ 2` and multiplicities `e i ≥ 1`, the exact generic
Pohlig-Hellman discrete-logarithm work decomposition is

    W_PH(s, p, e) = ∑ i ∈ s, (e i : ℝ) * √(p i),
    E_tot(s, e)   = ∑ i ∈ s, e i.

This file formalizes and machine-checks (0 sorry, 0 warnings, strictly core
axioms `propext`, `Classical.choice`, `Quot.sound`):
1. **Subgroup dominance** (`subgroup_dominance_nat`, `subgroup_dominance_real`,
   `sqrt_rmax_le_phWork`): total Pohlig-Hellman work dominates every single
   prime-power subgroup cost `e i * √(p i)` and in particular `W_PH ≥ √(r_max)`.
2. **Prime-power upper bound** (`prime_power_upper_bound_nat`,
   `prime_power_upper_bound_real`, `phWork_le_etot_mul_sqrt_rmax`):
   `e i * c i ≤ E_tot * c_max` and `W_PH ≤ E_tot * √(r_max)`.
3. **Full Pohlig-Hellman work sandwich** (`phWork_sandwich`):
   `√(r_max) ≤ W_PH ≤ E_tot * √(r_max)`.
4. **Total exponent logarithmic bound** (`two_pow_etot_le_prod`):
   `2 ^ E_tot ≤ N = ∏ i ∈ s, (p i) ^ (e i)` whenever `∀ i ∈ s, 2 ≤ p i`,
   confirming `E_tot ≤ log₂ N`.
5. **Prime-order immunity** (`prime_order_immunity_nat`,
   `prime_order_immunity_real`, `prime_order_phWork_eq_sqrt`,
   `cofactor_work_ratio_ge_inv_sqrt_h`): when cofactor `h = 1` (`N = r` prime),
   `r / N = 1`, `W_PH(r) = √r`, and `W_PH(N) / √N = 1`, yielding zero
   Pohlig-Hellman speedup (no sub-√r shortcut).
-/

namespace PohligHellmanDominance

section SubgroupDominanceAndBounds

variable {ι : Type*}

/-- Exact real-valued Pohlig-Hellman generic work `∑ i ∈ s, e_i * √(p_i)`. -/
noncomputable def phWork (s : Finset ι) (p e : ι → ℕ) : ℝ :=
  ∑ i ∈ s, (e i : ℝ) * Real.sqrt (p i : ℝ)

/-- Total prime-factor multiplicity `E_tot = ∑ i ∈ s, e_i`. -/
def totalExp (s : Finset ι) (e : ι → ℕ) : ℕ :=
  ∑ i ∈ s, e i

/-- Group order product `N = ∏ i ∈ s, (p_i) ^ (e_i)`. -/
def groupOrder (s : Finset ι) (p e : ι → ℕ) : ℕ :=
  ∏ i ∈ s, (p i) ^ (e i)

/-- Every prime-power term `(e i : ℝ) * √(p i)` is nonnegative. -/
theorem phTerm_nonneg (p e : ι → ℕ) (i : ι) :
    0 ≤ (e i : ℝ) * Real.sqrt (p i : ℝ) :=
  mul_nonneg (Nat.cast_nonneg _) (Real.sqrt_nonneg _)

/-- Total Pohlig-Hellman work is nonnegative. -/
theorem phWork_nonneg (s : Finset ι) (p e : ι → ℕ) :
    0 ≤ phWork s p e :=
  Finset.sum_nonneg (fun i _ => phTerm_nonneg p e i)

/-- **Subgroup dominance (`ℕ`)**: total work is at least any single subgroup's work. -/
theorem subgroup_dominance_nat (s : Finset ι) (w : ι → ℕ) (i : ι) (hi : i ∈ s) :
    w i ≤ ∑ j ∈ s, w j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) hi

/-- **Subgroup dominance (`ℝ`)**: total Pohlig-Hellman work dominates every
    prime-power subgroup cost `(e i : ℝ) * √(p i)`. -/
theorem subgroup_dominance_real (s : Finset ι) (p e : ι → ℕ) (i : ι) (hi : i ∈ s) :
    (e i : ℝ) * Real.sqrt (p i : ℝ) ≤ phWork s p e :=
  Finset.single_le_sum (fun j _ => phTerm_nonneg p e j) hi

/-- **Max-subgroup dominance (`ℕ`)**: `W_total ≥ W_max` for any upper-bounded
    subgroup maximum achieved in `s`. -/
theorem total_ge_max_subgroup (s : Finset ι) (w : ι → ℕ) (wmax : ℕ)
    (hach : ∃ i ∈ s, w i = wmax) :
    wmax ≤ ∑ j ∈ s, w j := by
  rcases hach with ⟨i, hi, rfl⟩
  exact subgroup_dominance_nat s w i hi

/-- **Largest-prime lower bound**: if `i₀ ∈ s` achieves `p i₀ = r_max` with
    multiplicity `e i₀ ≥ 1`, then `√(r_max) ≤ W_PH(s, p, e)`. -/
theorem sqrt_rmax_le_phWork (s : Finset ι) (p e : ι → ℕ) (rmax : ℕ)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hp₀ : p i₀ = rmax) (he₀ : 1 ≤ e i₀) :
    Real.sqrt (rmax : ℝ) ≤ phWork s p e := by
  have h1 : (1 : ℝ) ≤ (e i₀ : ℝ) := by exact_mod_cast he₀
  have hsq : 0 ≤ Real.sqrt (rmax : ℝ) := Real.sqrt_nonneg _
  have hmul : Real.sqrt (rmax : ℝ) ≤ (e i₀ : ℝ) * Real.sqrt (rmax : ℝ) := by
    calc Real.sqrt (rmax : ℝ) = 1 * Real.sqrt (rmax : ℝ) := (one_mul _).symm
      _ ≤ (e i₀ : ℝ) * Real.sqrt (rmax : ℝ) := mul_le_mul_of_nonneg_right h1 hsq
  have hdom := subgroup_dominance_real s p e i₀ hi₀
  rw [hp₀] at hdom
  exact le_trans hmul hdom

/-- **Prime-power upper bound (`ℕ`)**: if `c i ≤ c_max`, then
    `e i * c i ≤ E_tot * c_max`. -/
theorem prime_power_upper_bound_nat (s : Finset ι) (e c : ι → ℕ) (cmax : ℕ)
    (i : ι) (hi : i ∈ s) (hc : c i ≤ cmax) :
    e i * c i ≤ totalExp s e * cmax := by
  have he : e i ≤ totalExp s e := subgroup_dominance_nat s e i hi
  exact Nat.mul_le_mul he hc

/-- **Prime-power upper bound (`ℝ`)**: if `p i ≤ r_max`, then
    `e i * √(p i) ≤ E_tot * √(r_max)`. -/
theorem prime_power_upper_bound_real (s : Finset ι) (p e : ι → ℕ) (rmax : ℕ)
    (i : ι) (hi : i ∈ s) (hp : p i ≤ rmax) :
    (e i : ℝ) * Real.sqrt (p i : ℝ) ≤ (totalExp s e : ℝ) * Real.sqrt (rmax : ℝ) := by
  have he : (e i : ℝ) ≤ (totalExp s e : ℝ) := by
    exact_mod_cast subgroup_dominance_nat s e i hi
  have hsq : Real.sqrt (p i : ℝ) ≤ Real.sqrt (rmax : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hp)
  exact mul_le_mul he hsq (Real.sqrt_nonneg _) (Nat.cast_nonneg _)

/-- **Total Pohlig-Hellman upper bound**: if `∀ i ∈ s, p i ≤ r_max`, then
    `W_PH(s, p, e) ≤ E_tot * √(r_max)`. -/
theorem phWork_le_etot_mul_sqrt_rmax (s : Finset ι) (p e : ι → ℕ) (rmax : ℕ)
    (hmax : ∀ i ∈ s, p i ≤ rmax) :
    phWork s p e ≤ (totalExp s e : ℝ) * Real.sqrt (rmax : ℝ) := by
  unfold phWork totalExp
  rw [Nat.cast_sum, Finset.sum_mul]
  apply Finset.sum_le_sum
  intro i hi
  have hsq : Real.sqrt (p i : ℝ) ≤ Real.sqrt (rmax : ℝ) :=
    Real.sqrt_le_sqrt (by exact_mod_cast hmax i hi)
  exact mul_le_mul_of_nonneg_left hsq (Nat.cast_nonneg _)

/-- **Full Pohlig-Hellman work sandwich**:
    `√(r_max) ≤ W_PH(s, p, e) ≤ E_tot * √(r_max)`. -/
theorem phWork_sandwich (s : Finset ι) (p e : ι → ℕ) (rmax : ℕ)
    (hmax : ∀ i ∈ s, p i ≤ rmax)
    (i₀ : ι) (hi₀ : i₀ ∈ s) (hp₀ : p i₀ = rmax) (he₀ : 1 ≤ e i₀) :
    Real.sqrt (rmax : ℝ) ≤ phWork s p e ∧
      phWork s p e ≤ (totalExp s e : ℝ) * Real.sqrt (rmax : ℝ) :=
  ⟨sqrt_rmax_le_phWork s p e rmax i₀ hi₀ hp₀ he₀,
   phWork_le_etot_mul_sqrt_rmax s p e rmax hmax⟩

/-- **Logarithmic exponent-sum bound**: if every prime factor satisfies `p i ≥ 2`,
    then `2 ^ E_tot ≤ N = ∏ i ∈ s, (p i) ^ (e i)`, so `E_tot ≤ log₂ N`. -/
theorem two_pow_etot_le_prod (s : Finset ι) (p e : ι → ℕ)
    (hp2 : ∀ i ∈ s, 2 ≤ p i) :
    2 ^ totalExp s e ≤ groupOrder s p e := by
  unfold totalExp groupOrder
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a t hat ih =>
    rw [Finset.sum_cons, Finset.prod_cons, pow_add]
    have ha : 2 ^ e a ≤ p a ^ e a :=
      Nat.pow_le_pow_left (hp2 a (Finset.mem_cons_self a t)) (e a)
    have ht : 2 ^ ∑ x ∈ t, e x ≤ ∏ x ∈ t, p x ^ e x :=
      ih (fun i hi => hp2 i (Finset.mem_cons_of_mem hi))
    exact Nat.mul_le_mul ha ht

end SubgroupDominanceAndBounds

section PrimeOrderImmunity

/-- **Prime-order immunity (`ℕ`)**: when cofactor `h = 1` (`N = h * r`),
    `r = N` and `r / N = 1`. -/
theorem prime_order_immunity_nat (r h : ℕ) (hr : 0 < r) (hh : h = 1) :
    r / (h * r) = 1 := by
  subst hh
  rw [one_mul, Nat.div_self hr]

/-- **Prime-order immunity (`ℝ`)**: when cofactor `h = 1` and `r > 0`,
    `(r : ℝ) / ((h : ℝ) * (r : ℝ)) = 1`. -/
theorem prime_order_immunity_real (r h : ℕ) (hr : 0 < r) (hh : h = 1) :
    (r : ℝ) / ((h : ℝ) * (r : ℝ)) = 1 := by
  subst hh
  have hrne : (r : ℝ) ≠ 0 := by exact_mod_cast Nat.ne_of_gt hr
  simp [hrne]

/-- **Exact prime-order work**: for a singleton prime-order group `N = r^1`,
    `W_PH = √r` and `E_tot = 1`, so Pohlig-Hellman gives zero speedup. -/
theorem prime_order_phWork_eq_sqrt (r : ℕ) :
    phWork ({()} : Finset Unit) (fun _ => r) (fun _ => 1) = Real.sqrt (r : ℝ) := by
  simp [phWork]

/-- **Cofactor work-ratio lower bound**: if `N = h * r` with `h ≥ 1`, `r ≥ 1`,
    and `W_PH ≥ √r`, then `W_PH / √N ≥ 1 / √h`. In particular, for prime-order
    groups (`h = 1`), `W_PH / √N ≥ 1` (exact immunity to Pohlig-Hellman). -/
theorem cofactor_work_ratio_ge_inv_sqrt_h (h r : ℕ) (W : ℝ)
    (hh : 0 < h) (hr : 0 < r) (hW : Real.sqrt (r : ℝ) ≤ W) :
    1 / Real.sqrt (h : ℝ) ≤ W / Real.sqrt ((h * r : ℕ) : ℝ) := by
  have hhpos : (0 : ℝ) < (h : ℝ) := by exact_mod_cast hh
  have hrpos : (0 : ℝ) < (r : ℝ) := by exact_mod_cast hr
  have hsh : 0 < Real.sqrt (h : ℝ) := Real.sqrt_pos.mpr hhpos
  have hsr : 0 < Real.sqrt (r : ℝ) := Real.sqrt_pos.mpr hrpos
  have hsplit : Real.sqrt ((h * r : ℕ) : ℝ) = Real.sqrt (h : ℝ) * Real.sqrt (r : ℝ) := by
    rw [Nat.cast_mul, Real.sqrt_mul (le_of_lt hhpos)]
  rw [hsplit]
  have h1 : 1 / Real.sqrt (h : ℝ) =
      Real.sqrt (r : ℝ) / (Real.sqrt (h : ℝ) * Real.sqrt (r : ℝ)) := by
    field_simp [ne_of_gt hsh, ne_of_gt hsr]
  rw [h1]
  exact div_le_div_of_nonneg_right hW (le_of_lt (mul_pos hsh hsr))

/-- **Prime-order unit ratio**: when `h = 1`, `1 / √h = 1`, so `W ≥ √r`
    immediately forces `W / √N ≥ 1` (zero Pohlig-Hellman reduction). -/
theorem prime_order_ratio_ge_one (r : ℕ) (W : ℝ) (hr : 0 < r)
    (hW : Real.sqrt (r : ℝ) ≤ W) :
    1 ≤ W / Real.sqrt ((1 * r : ℕ) : ℝ) := by
  have h := cofactor_work_ratio_ge_inv_sqrt_h 1 r W (by decide) hr hW
  simpa using h

/-- **Generic-group square-root barrier preserved on prime-order subgroups**:
    achieving probability `≥ 1/2` in the generic group model requires
    `2 * (C(t + 2, 2) + 1) ≥ r` (no sub-√r shortcut). -/
theorem prime_order_ggm_barrier (r t : ℕ) (hr : 0 < r)
    (hprob : (1 : ℚ) / 2 ≤ ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) / (r : ℚ)) :
    r ≤ 2 * (Nat.choose (t + 2) 2 + 1) := by
  have hrq : (0 : ℚ) < (r : ℚ) := by exact_mod_cast hr
  have hmul : (r : ℚ) ≤ 2 * ((Nat.choose (t + 2) 2 + 1 : ℕ) : ℚ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℚ) < 2) hrq] at hprob
    linarith
  exact_mod_cast hmul

end PrimeOrderImmunity

end PohligHellmanDominance
