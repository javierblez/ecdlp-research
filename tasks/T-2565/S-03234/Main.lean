import Mathlib

/-!
# T-2565: Pohlig-Hellman subgroup dominance, prime-power upper bound, and prime-order immunity
-/

namespace PohligHellmanWork

/-- **Subgroup dominance**: the total work is at least any single subgroup's work. -/
theorem subgroup_dominance {ι : Type*} (s : Finset ι) (w : ι → ℕ) (i : ι) (hi : i ∈ s) :
    w i ≤ ∑ j ∈ s, w j :=
  Finset.single_le_sum (fun j _ => Nat.zero_le (w j)) hi

/-- **Prime-power upper bound**: if every prime-order subgroup work `c j` is at most `cmax`,
then `e i * c i ≤ (Σ j, e j) * cmax` for every `i`. -/
theorem prime_power_bound {ι : Type*} [Fintype ι] (e c : ι → ℕ) (cmax : ℕ)
    (hc : ∀ j, c j ≤ cmax) (i : ι) :
    e i * c i ≤ (∑ j, e j) * cmax := by
  have h1 : e i ≤ ∑ j, e j :=
    Finset.single_le_sum (fun j _ => Nat.zero_le (e j)) (Finset.mem_univ i)
  exact Nat.mul_le_mul h1 (hc i)

/-- **Prime-order immunity**: when the cofactor is `h = 1`, `r / (h * r) = 1`. -/
theorem prime_order_immunity (r h : ℕ) (hr : 0 < r) (hh : h = 1) :
    r / (h * r) = 1 := by
  subst hh
  rw [one_mul, Nat.div_self hr]

/-- **Work bounds**: if `0 ≤ f i ≤ M` for all `i`, some `i0` has `f i0 = M` with `e i0 ≥ 1`,
then `M ≤ Σ e_i f_i ≤ (Σ e_i) M`. -/
theorem work_bounds {ι : Type*} [Fintype ι] (e : ι → ℕ) (f : ι → ℚ) (M : ℚ)
    (hf : ∀ i, 0 ≤ f i ∧ f i ≤ M) (i0 : ι) (h0 : f i0 = M) (he0 : 1 ≤ e i0) :
    M ≤ ∑ i, (e i : ℚ) * f i ∧ ∑ i, (e i : ℚ) * f i ≤ (∑ i, (e i : ℚ)) * M := by
  constructor
  · have hterm : (e i0 : ℚ) * f i0 = (e i0 : ℚ) * M := by rw [h0]
    have hle : (e i0 : ℚ) * f i0 ≤ ∑ i, (e i : ℚ) * f i :=
      Finset.single_le_sum (f := fun i => (e i : ℚ) * f i)
        (fun i _ => mul_nonneg (Nat.cast_nonneg _) (hf i).1) (Finset.mem_univ i0)
    rw [h0] at hle
    have hM : M ≤ (e i0 : ℚ) * M := by
      have : (1 : ℚ) ≤ (e i0 : ℚ) := by exact_mod_cast he0
      nlinarith [hf i0 |>.1]
    linarith
  · rw [Finset.sum_mul]
    apply Finset.sum_le_sum
    intro i _
    exact mul_le_mul_of_nonneg_left (hf i).2 (Nat.cast_nonneg _)

end PohligHellmanWork
