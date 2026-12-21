import Mathlib.Tactic

/-!
# Equivalence-Class Automorphism Quotients, `√|G|` Speedup, and Barrier Preservation (D-06/D-01)

Original Lean 4 + Mathlib formalization of the exact speedup and complexity-barrier
laws for equivalence-class Pollard rho on curves with an automorphism group `G_aut`
of order `k ∈ {2, 4, 6}` (negation `G_2`, `j=1728` `G_4`, `j=0` `G_6`):

1. `aut_speedup_sq`: for search space `N > 0` and orbit size `k > 0`, the ratio of
   expected birthday steps `√(π * N / 2) / √(π * N / (2 * k))` squared equals `k`.
2. `aut_g2_g4_g6_ordering`: strict speedup ordering `1 < √2 < √4 = 2 < √6`.
3. `aut_dp_memory_reduction`: at fixed DP rate `p > 0`, reducing expected walk
   length by `√k` reduces expected stored DPs by the exact same factor `√k`.
4. `aut_collision_recovery`: if `u • P = v • (ψ P)` where `ψ P = λ • P`, then
   `(addOrderOf P : ℤ) ∣ (u - v * λ)`.
5. `aut_orbit_collision_recovery`: for any automorphism power `ψ^[j]` with
   `ψ^[j] P = λ ^ j • P`, a collision `u • P = v • ψ^[j] P` yields
   `(addOrderOf P : ℤ) ∣ (u - v * λ ^ j)`.
6. `aut_constant_preserves_sqrt_exponent`: for any `k ≥ 1` and `N > 1`,
   `Real.log (Real.sqrt (N / k)) / Real.log N = 1 / 2 - Real.log k / (2 * Real.log N)`
   (constant-factor speedup only; does not alter the `1/2` generic exponent).
-/

namespace EndoQuotientSpeedup

/-- **1. Squared birthday speedup equals the orbit size `k`**. -/
theorem aut_speedup_sq {N k : ℝ} (hN : 0 < N) (hk : 0 < k) :
    (Real.sqrt (Real.pi * N / 2) / Real.sqrt (Real.pi * N / (2 * k))) ^ 2 = k := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [div_pow, Real.sq_sqrt (by positivity), Real.sq_sqrt (by positivity)]
  field_simp [ne_of_gt hpi, ne_of_gt hN, ne_of_gt hk]

/-- **2. Strict automorphism speedup ordering**: `1 < √2 < 2 = √4 < √6`. -/
theorem aut_g2_g4_g6_ordering :
    1 < Real.sqrt 2 ∧ Real.sqrt 2 < Real.sqrt 4 ∧ Real.sqrt 4 = 2 ∧ Real.sqrt 4 < Real.sqrt 6 := by
  refine ⟨?_, ?_, ?_, ?_⟩
  · calc (1 : ℝ) = Real.sqrt 1 := by norm_num
      _ < Real.sqrt 2 := Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)
  · norm_num
  · exact Real.sqrt_lt_sqrt (by norm_num) (by norm_num)

/-- **3. DP storage scales identically by `1 / √k`** at fixed distinguishing rate `p`. -/
theorem aut_dp_memory_reduction {p N k : ℝ} (hp : 0 < p) (hN : 0 < N) (hk : 0 < k) :
    p * Real.sqrt (Real.pi * N / (2 * k)) =
      (p * Real.sqrt (Real.pi * N / 2)) / Real.sqrt k := by
  have hpi : 0 < Real.pi := Real.pi_pos
  have hsplit : Real.pi * N / (2 * k) = (Real.pi * N / 2) / k := by ring
  rw [hsplit, Real.sqrt_div (by positivity)]
  ring

/-- **4. Exact collision recovery for endomorphism orbit `u • P = v • (ψ P)`**. -/
theorem aut_collision_recovery {G : Type*} [AddCommGroup G]
    {P : G} (ψ : G →+ G) {lam u v : ℤ}
    (hlam : ψ P = lam • P) (hcol : u • P = v • ψ P) :
    (addOrderOf P : ℤ) ∣ (u - v * lam) := by
  apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
  rw [sub_smul, ← smul_smul, ← hlam, hcol, sub_self]

/-- **5. Exact collision recovery for arbitrary orbit power `ψ^[j]`**. -/
theorem aut_orbit_collision_recovery {G : Type*} [AddCommGroup G]
    {P : G} (ψ : G →+ G) {lam u v : ℤ} (hlam : ψ P = lam • P) :
    ∀ j : ℕ, u • P = v • ψ^[j] P → (addOrderOf P : ℤ) ∣ (u - v * lam ^ j) := by
  have hpow : ∀ j : ℕ, ψ^[j] P = lam ^ j • P := by
    intro j
    induction j with
    | zero => simp
    | succ m ih =>
      rw [Function.iterate_succ_apply', ih, map_zsmul, hlam, smul_smul, pow_succ]
  intro j hcol
  rw [hpow j] at hcol
  apply addOrderOf_dvd_iff_zsmul_eq_zero.mpr
  rw [sub_smul, ← smul_smul, hcol, sub_self]

/-- **6. Constant orbit reduction preserves the asymptotic `1/2` generic exponent**. -/
theorem aut_constant_preserves_sqrt_exponent {N k : ℝ} (hN : 1 < N) (hk : 1 ≤ k) :
    Real.log (Real.sqrt (N / k)) / Real.log N =
      1 / 2 - Real.log k / (2 * Real.log N) := by
  have hN0 : 0 < N := by linarith
  have hk0 : 0 < k := by linarith
  have hlogN : Real.log N ≠ 0 := ne_of_gt (Real.log_pos hN)
  rw [Real.log_sqrt (by positivity), Real.log_div (ne_of_gt hN0) (ne_of_gt hk0)]
  field_simp [hlogN]

end EndoQuotientSpeedup
