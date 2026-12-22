import Mathlib

/-!
CycloCheon.3: exact cubic work lower bound and prime-index cyclotomic classification.

For the two-stage auxiliary-input cost W(d, N) = d + sqrt(N / d) with d > 0,
the exact polynomial identity
  4 * (d + x)^3 - 27 * d * x^2 = (x - 2*d)^2 * (4*x + d)
gives 4 * W(d, N)^3 >= 27 * N and hence W(d, N) >= (27*N/4)^(1/3).
For prime extension index k >= 3 and N = Phi_k(r) = 1 + r + ... + r^(k-1)
we have N >= r^(k-1) >= r^2, which yields
  W(d, N) >= (27/4)^(1/3) * r^((k-1)/3)
and therefore W(d, N) / sqrt(r) >= (27/4)^(1/3) * r^((2*k-5)/6),
which tends to infinity with r. This is a divisor-set cost barrier in the
Cheon auxiliary-input model, not an unconditional lower bound on arbitrary
auxiliary-input ECDLP algorithms.
-/

namespace CycloCheon

theorem cubic_identity (d x : ℝ) :
    4 * (d + x) ^ 3 - 27 * d * x ^ 2 = (x - 2 * d) ^ 2 * (4 * x + d) := by
  ring

theorem work_ge_cube (N d : ℝ) (hN : 0 < N) (hd : 0 < d) :
    27 * N ≤ 4 * (d + Real.sqrt (N / d)) ^ 3 := by
  set x : ℝ := Real.sqrt (N / d) with hx
  have hx_nonneg : 0 ≤ x := Real.sqrt_nonneg _
  have hx_sq : x ^ 2 = N / d := by
    rw [hx]
    exact Real.sq_sqrt (le_of_lt (div_pos hN hd))
  have hprod : 0 ≤ (x - 2 * d) ^ 2 * (4 * x + d) := by
    apply mul_nonneg (sq_nonneg _)
    nlinarith
  have hident : 4 * (d + x) ^ 3 - 27 * d * x ^ 2 = (x - 2 * d) ^ 2 * (4 * x + d) :=
    cubic_identity d x
  have hdx : 27 * d * x ^ 2 = 27 * N := by
    rw [hx_sq]
    field_simp [hd.ne']
  nlinarith

theorem work_lower_bound (N d : ℝ) (hN : 0 < N) (hd : 0 < d) :
    (27 * N / 4) ^ (1 / 3 : ℝ) ≤ d + Real.sqrt (N / d) := by
  set W : ℝ := d + Real.sqrt (N / d) with hW
  have hW_nonneg : 0 ≤ W := by
    rw [hW]
    have := Real.sqrt_nonneg (N / d)
    linarith
  have hcube : 27 * N / 4 ≤ W ^ 3 := by
    have h := work_ge_cube N d hN hd
    rw [← hW] at h
    nlinarith
  have hbase : 0 ≤ 27 * N / 4 := by positivity
  have hrpow := Real.rpow_le_rpow hbase hcube (by norm_num : (0 : ℝ) ≤ 1 / 3)
  have hleft : (W ^ 3) ^ (1 / 3 : ℝ) = W := by
    rw [← Real.rpow_natCast W 3]
    rw [← Real.rpow_mul hW_nonneg]
    norm_num
  have hright : (27 * N / 4) ^ (1 / 3 : ℝ) = (27 * N / 4) ^ (1 / 3 : ℝ) := rfl
  rw [hleft] at hrpow
  exact hrpow

theorem equality_of_cube (N d : ℝ) (hd : 0 < d) (hopt : d ^ 3 = N / 4) :
    4 * (d + Real.sqrt (N / d)) ^ 3 = 27 * N := by
  have hratio : N / d = (2 * d) ^ 2 := by
    field_simp [hd.ne']
    nlinarith
  have hsqrt : Real.sqrt (N / d) = 2 * d := by
    rw [hratio]
    exact Real.sqrt_sq (by linarith)
  have hdN : d * (2 * d) ^ 2 = N := by
    nlinarith
  have hident := cubic_identity d (2 * d)
  have hzero : (2 * d - 2 * d) ^ 2 * (4 * (2 * d) + d) = 0 := by ring
  rw [hsqrt]
  nlinarith

theorem equality_at_real_optimum (N : ℝ) (hN : 0 < N) :
    4 * ((N / 4) ^ (1 / 3 : ℝ) + Real.sqrt (N / ((N / 4) ^ (1 / 3 : ℝ)))) ^ 3 = 27 * N := by
  have hbase : 0 ≤ N / 4 := by positivity
  have hdpos : 0 < (N / 4) ^ (1 / 3 : ℝ) := by
    exact Real.rpow_pos_of_pos (by positivity : 0 < N / 4) _
  have hcube : ((N / 4) ^ (1 / 3 : ℝ)) ^ 3 = N / 4 := by
    rw [← Real.rpow_natCast ((N / 4) ^ (1 / 3 : ℝ)) 3]
    rw [← Real.rpow_mul hbase]
    norm_num
  exact equality_of_cube N ((N / 4) ^ (1 / 3 : ℝ)) hdpos hcube

def cyclotomic (k : ℕ) (r : ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, r ^ i

theorem cyclotomic_pos (k : ℕ) (r : ℝ) (hr : 0 ≤ r) (hk : 1 ≤ k) :
    0 < cyclotomic k r := by
  unfold cyclotomic
  have hmem : 0 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hnn : ∀ i ∈ Finset.range k, 0 ≤ r ^ i := by
    intro i _
    exact pow_nonneg hr i
  have hle := Finset.single_le_sum (f := fun i : ℕ => r ^ i) hnn hmem
  have hle' : (1 : ℝ) ≤ ∑ i ∈ Finset.range k, r ^ i := by simpa using hle
  linarith

theorem cyclotomic_ge_top (k : ℕ) (r : ℝ) (hr : 1 ≤ r) (hk : 2 ≤ k) :
    r ^ (k - 1) ≤ cyclotomic k r := by
  unfold cyclotomic
  have hmem : k - 1 ∈ Finset.range k := Finset.mem_range.mpr (by omega)
  have hnn : ∀ i ∈ Finset.range k, 0 ≤ r ^ i := by
    intro i _
    exact pow_nonneg (by linarith) i
  have hle := Finset.single_le_sum (f := fun i : ℕ => r ^ i) hnn hmem
  simpa using hle

theorem r_sq_le_top_pow (k : ℕ) (r : ℝ) (hr : 1 ≤ r) (hk : 3 ≤ k) :
    r ^ 2 ≤ r ^ (k - 1) := by
  have hk' : k - 1 = 2 + (k - 3) := by omega
  rw [hk', pow_add]
  have h1 : 1 ≤ r ^ (k - 3) := one_le_pow₀ hr
  have h2 : 0 ≤ r ^ 2 := by positivity
  have h3 : r ^ 2 * 1 ≤ r ^ 2 * r ^ (k - 3) := mul_le_mul_of_nonneg_left h1 h2
  simpa using h3

theorem cyclotomic_ge_r_sq (k : ℕ) (r : ℝ) (hr : 1 ≤ r) (hk : 3 ≤ k) :
    r ^ 2 ≤ cyclotomic k r :=
  le_trans (r_sq_le_top_pow k r hr hk) (cyclotomic_ge_top k r hr (by omega))

theorem cyclotomic_work_lower (k : ℕ) (r d : ℝ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hd : 0 < d) :
    (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (((k - 1 : ℕ) : ℝ) / 3) ≤
      d + Real.sqrt (cyclotomic k r / d) := by
  set N : ℝ := cyclotomic k r with hNdef
  have hr0 : 0 ≤ r := by linarith
  have hNpos : 0 < N := by
    rw [hNdef]
    exact cyclotomic_pos k r hr0 (by omega)
  have hNr : r ^ (k - 1) ≤ N := by
    rw [hNdef]
    exact cyclotomic_ge_top k r hr (by omega)
  have hbase : (27 / 4 : ℝ) ≤ (27 / 4 : ℝ) := le_rfl
  have hNnonneg : 0 ≤ N := le_of_lt hNpos
  have hroot : N ^ (1 / 3 : ℝ) ≥ (r ^ (k - 1 : ℕ)) ^ (1 / 3 : ℝ) := by
    exact Real.rpow_le_rpow (by positivity) hNr (by norm_num)
  have hroot_r : (r ^ (k - 1 : ℕ)) ^ (1 / 3 : ℝ) = r ^ (((k - 1 : ℕ) : ℝ) / 3) := by
    rw [← Real.rpow_natCast r (k - 1)]
    rw [← Real.rpow_mul hr0]
    congr 1
    ring
  have hc_nonneg : 0 ≤ (27 / 4 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  have hmul : (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (((k - 1 : ℕ) : ℝ) / 3) ≤
      (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) := by
    apply mul_le_mul_of_nonneg_left _ hc_nonneg
    rw [← hroot_r]
    exact hroot
  have hlb := work_lower_bound N d hNpos hd
  have hsplit : (27 * N / 4) ^ (1 / 3 : ℝ) = (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * N ^ (1 / 3 : ℝ) := by
    rw [show 27 * N / 4 = (27 / 4 : ℝ) * N by ring]
    exact Real.mul_rpow (by positivity) hNnonneg
  rw [hsplit] at hlb
  exact le_trans hmul hlb

theorem cyclotomic_work_ge_r_two_thirds (k : ℕ) (r d : ℝ) (hk : 3 ≤ k) (hr : 1 ≤ r) (hd : 0 < d) :
    (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (2 / 3 : ℝ) ≤
      d + Real.sqrt (cyclotomic k r / d) := by
  have h := cyclotomic_work_lower k r d hk hr hd
  have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ k)]
    norm_num
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : (2 / 3 : ℝ) ≤ ((k - 1 : ℕ) : ℝ) / 3 := by
    rw [hcast]
    nlinarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le hr hexp
  have hc : 0 ≤ (27 / 4 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left hrpow hc) h

theorem ratio_bound (k : ℕ) (r d : ℝ) (hk : 3 ≤ k) (hr : 1 < r) (hd : 0 < d) :
    (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ ((2 * (k : ℝ) - 5) / 6) ≤
      (d + Real.sqrt (cyclotomic k r / d)) / Real.sqrt r := by
  have hr1 : 1 ≤ r := le_of_lt hr
  have hW := cyclotomic_work_lower k r d hk hr1 hd
  have hsqrt_pos : 0 < Real.sqrt r := Real.sqrt_pos.mpr (by linarith : 0 < r)
  rw [le_div_iff₀ hsqrt_pos]
  calc
    (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ ((2 * (k : ℝ) - 5) / 6) * Real.sqrt r
        = (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (((k - 1 : ℕ) : ℝ) / 3) := by
          rw [Real.sqrt_eq_rpow]
          have hcast : ((k - 1 : ℕ) : ℝ) = (k : ℝ) - 1 := by
            rw [Nat.cast_sub (by omega : 1 ≤ k)]
            norm_num
          rw [hcast]
          have hpow : r ^ ((2 * (k : ℝ) - 5) / 6) * r ^ (1 / 2 : ℝ) =
              r ^ (((k : ℝ) - 1) / 3) := by
            rw [← Real.rpow_add (by linarith : 0 < r)]
            congr 1
            ring
          calc
            (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ ((2 * (k : ℝ) - 5) / 6) * r ^ (1 / 2 : ℝ)
                = (27 / 4 : ℝ) ^ (1 / 3 : ℝ) *
                    (r ^ ((2 * (k : ℝ) - 5) / 6) * r ^ (1 / 2 : ℝ)) := by ring
            _ = (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (((k : ℝ) - 1) / 3) := by rw [hpow]
    _ ≤ d + Real.sqrt (cyclotomic k r / d) := hW

theorem ratio_bound_criterion_exponent (k : ℕ) (r d : ℝ) (hk : 3 ≤ k) (hr : 1 < r) (hd : 0 < d) :
    (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ (((k : ℝ) - 3) / 6) ≤
      (d + Real.sqrt (cyclotomic k r / d)) / Real.sqrt r := by
  have hsharp := ratio_bound k r d hk hr hd
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : ((k : ℝ) - 3) / 6 ≤ (2 * (k : ℝ) - 5) / 6 := by nlinarith
  have hrpow := Real.rpow_le_rpow_of_exponent_le (le_of_lt hr) hexp
  have hc : 0 ≤ (27 / 4 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  exact le_trans (mul_le_mul_of_nonneg_left hrpow hc) hsharp

theorem ratio_tendsto_atTop (k : ℕ) (hk : 3 ≤ k) :
    Filter.Tendsto
      (fun r : ℝ => (27 / 4 : ℝ) ^ (1 / 3 : ℝ) * r ^ ((2 * (k : ℝ) - 5) / 6))
      Filter.atTop Filter.atTop := by
  have hk3 : (3 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hexp : 0 < (2 * (k : ℝ) - 5) / 6 := by nlinarith
  have hconst : 0 < (27 / 4 : ℝ) ^ (1 / 3 : ℝ) := by positivity
  exact Filter.Tendsto.const_mul_atTop hconst (tendsto_rpow_atTop hexp)

end CycloCheon
