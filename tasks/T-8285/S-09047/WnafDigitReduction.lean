import Mathlib.Tactic

/-!
# T-8285 companion: w-NAF signed odd-digit reduction modulo 2^w and (w - 1) zero-gap guarantee

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R363`.

Proves `ECDLP.R363.H1`: for even `H > 1` (modeling `H = 2^(w - 1)` for `w ≥ 2`),
any odd residue `r ∈ [0, 2*H)` with `(2*H) ∣ (k - r)` maps via
`d = if r < H then r else r - 2*H` to an odd signed digit satisfying
`-(H - 1) ≤ d ≤ H - 1` and `(2*H) ∣ (k - d)`.

Also formalizes the specialization to `H = 2^(w - 1)`, the exact step
reconstruction invariant `k = d + 2 * ((k - d) / 2)`, and the `(w - 1)`
zero-gap guarantee that the next `w - 1` halvings after emitting `d` are even.
-/

namespace ECDLP.R363

/-- **T-8285 target theorem `ECDLP.R363.H1`**: for even `H > 1` and any odd
residue `r ∈ [0, 2*H)` with `(2*H) ∣ (k - r)`, the centered signed digit
`d = if r < H then r else r - 2*H` is odd, satisfies `-(H - 1) ≤ d ≤ H - 1`,
and satisfies `(2*H) ∣ (k - d)`. -/
theorem H1 (H r k : ℤ)
    (hH_even : Even H)
    (hH_gt : 1 < H)
    (hr_odd : Odd r)
    (hr_lo : 0 ≤ r)
    (hr_hi : r < 2 * H)
    (hdiv : (2 * H) ∣ (k - r)) :
    let d : ℤ := if r < H then r else r - 2 * H
    Odd d ∧ -(H - 1) ≤ d ∧ d ≤ H - 1 ∧ (2 * H) ∣ (k - d) := by
  intro d
  rcases hH_even with ⟨h, rfl⟩
  rcases hr_odd with ⟨m, rfl⟩
  rcases hdiv with ⟨q, hq⟩
  by_cases hlt : 2 * m + 1 < h + h
  · have hd : d = 2 * m + 1 := by simp [d, hlt]
    rw [hd]
    refine ⟨⟨m, rfl⟩, by omega, by omega, ⟨q, hq⟩⟩
  · have hd : d = 2 * m + 1 - 2 * (h + h) := by simp [d, hlt]
    rw [hd]
    refine ⟨⟨m - (h + h), by ring⟩, by omega, by omega, ?_⟩
    refine ⟨q + 1, ?_⟩
    linarith

/-- Specialization of `H1` to `H = 2^(w - 1)` for any window width `w ≥ 2` and
odd integer `k`, using `r = k % (2^w)`. Also establishes the exact step
reconstruction `k = d + 2 * ((k - d) / 2)` and divisibility `2^(w - 1) ∣ ((k - d) / 2)`. -/
theorem wnaf_step_pow2 (w : ℕ) (hw : 2 ≤ w) (k : ℤ) (hk : Odd k) :
    let H : ℤ := (2 : ℤ) ^ (w - 1)
    let r : ℤ := k % (2 * H)
    let d : ℤ := if r < H then r else r - 2 * H
    Odd d ∧
    -(H - 1) ≤ d ∧
    d ≤ H - 1 ∧
    (2 * H) ∣ (k - d) ∧
    k = d + 2 * ((k - d) / 2) ∧
    H ∣ ((k - d) / 2) := by
  intro H r d
  have hH_pos : 0 < H := by
    dsimp only [H]
    positivity
  have hH_even : Even H := by
    obtain ⟨m, hm⟩ : ∃ m, w - 1 = m + 1 := ⟨w - 2, by omega⟩
    dsimp only [H]
    rw [hm, pow_succ]
    exact ⟨(2 : ℤ) ^ m, by ring⟩
  have hH_gt : 1 < H := by
    obtain ⟨m, hm⟩ : ∃ m, w - 1 = m + 1 := ⟨w - 2, by omega⟩
    dsimp only [H]
    rw [hm, pow_succ]
    have hpow : (1 : ℤ) ≤ (2 : ℤ) ^ m := by
      exact one_le_pow₀ (by norm_num : (1 : ℤ) ≤ 2)
    linarith
  have h2H_pos : 0 < 2 * H := by linarith
  have hr_lo : 0 ≤ r := Int.emod_nonneg k (ne_of_gt h2H_pos)
  have hr_hi : r < 2 * H := Int.emod_lt_of_pos k h2H_pos
  have hdiv_r : (2 * H) ∣ (k - r) := by
    dsimp only [r]
    rw [Int.dvd_iff_emod_eq_zero]
    simp [Int.sub_emod]
  have hr_odd : Odd r := by
    rcases hk with ⟨a, rfl⟩
    rcases hdiv_r with ⟨q, hq⟩
    refine ⟨a - H * q, ?_⟩
    linarith
  have h1 := H1 H r k hH_even hH_gt hr_odd hr_lo hr_hi hdiv_r
  rcases h1 with ⟨hd_odd, hd_lo, hd_hi, hd_div⟩
  rcases hd_div with ⟨q, hq⟩
  have hdiv2 : (k - d) / 2 = H * q := by
    have hmul : k - d = 2 * (H * q) := by linarith
    rw [hmul, Int.mul_ediv_cancel_left (H * q) (by norm_num : (2 : ℤ) ≠ 0)]
  refine ⟨hd_odd, hd_lo, hd_hi, ⟨q, hq⟩, ?_, ⟨q, hdiv2⟩⟩
  linarith

/-- Exact `w - 1` zero-gap guarantee: if `2^(w - 1) ∣ k'`, then for every
shift `0 ≤ j < w - 1`, `k' / 2^j` is even (so the `w`-NAF recoder emits `0`
for the next `w - 1` bit positions, ensuring gap `≥ w` between nonzero digits). -/
theorem wnaf_zero_gap_even (w j : ℕ) (hj : j < w - 1) (k' : ℤ)
    (hdiv : ((2 : ℤ) ^ (w - 1)) ∣ k') :
    Even (k' / (2 : ℤ) ^ j) := by
  rcases hdiv with ⟨q, rfl⟩
  obtain ⟨t, ht⟩ : ∃ t, w - 1 = j + (t + 1) := ⟨w - 1 - j - 1, by omega⟩
  rw [ht, pow_add, pow_succ]
  have hne : (2 : ℤ) ^ j ≠ 0 := pow_ne_zero j (by norm_num)
  have hrew : (2 : ℤ) ^ j * ((2 : ℤ) ^ t * 2) * q = (2 : ℤ) ^ j * ((2 : ℤ) ^ t * 2 * q) := by
    ring
  rw [hrew, Int.mul_ediv_cancel_left _ hne]
  exact ⟨(2 : ℤ) ^ t * q, by ring⟩

/-- Combined `w`-NAF zero-gap theorem directly from an odd scalar `k` and
window width `w ≥ 2`: after emitting the signed odd digit `d` and halving
to `k' = (k - d) / 2`, all `w - 1` subsequent halvings `k' / 2^j` (`j < w - 1`)
are even. -/
theorem wnaf_next_digits_zero (w : ℕ) (hw : 2 ≤ w) (k : ℤ) (hk : Odd k) :
    let H : ℤ := (2 : ℤ) ^ (w - 1)
    let r : ℤ := k % (2 * H)
    let d : ℤ := if r < H then r else r - 2 * H
    let k' : ℤ := (k - d) / 2
    ∀ j : ℕ, j < w - 1 → Even (k' / (2 : ℤ) ^ j) := by
  intro H r d k' j hj
  have hstep := wnaf_step_pow2 w hw k hk
  exact wnaf_zero_gap_even w j hj k' hstep.2.2.2.2.2

/-- Exact radix-2 evaluation of a `w`-NAF digit list (least significant digit first). -/
def evalWnaf : List ℤ → ℤ
  | [] => 0
  | d :: ds => d + 2 * evalWnaf ds

/-- One step of `w`-NAF recoding preserves the exact integer value under `evalWnaf`. -/
theorem evalWnaf_step (d k : ℤ) (ds : List ℤ)
    (hstep : k = d + 2 * ((k - d) / 2))
    (hrec : evalWnaf ds = (k - d) / 2) :
    evalWnaf (d :: ds) = k := by
  simp only [evalWnaf, hrec]
  linarith

end ECDLP.R363
