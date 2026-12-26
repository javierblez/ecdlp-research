import Mathlib.Tactic

/-!
# T-9497 (`ECDLP.R973J0.H1`): Single-Fold Crandall Reduction Modulo `p = M - c`

Standalone Lean 4 + Mathlib formalization in namespace `ECDLP.R973J0` (Wave `R973` on `T-0104`):
1. Exact reduction contract `ECDLP.R973J0.H1`: for `p M c q r : ℤ` with `p = M - c`,
   proves `p ∣ ((q * M + r) - (q * c + r))` constructively.
2. Universal `[CommRing R]` identity & divisibility, `Int.ModEq` congruence form, and
   inductive radix-power folding `p ∣ (M ^ n - c ^ n)`.
3. Executable single-fold Crandall step `foldStep M c x := (x / M) * c + x % M`, inductive
   `n`-fold congruence `p ∣ (x - (foldStep M c)^[n] x)`, single-step range bound `< (c + 1) * M`,
   two-step carry bound `< 2 * p` when `c ^ 2 + 2 * c < M`, and end-to-end canonical equality
   `(if p ≤ z then z - p else z) = x % p` for every `x ∈ [0, M ^ 2)`.
-/

namespace ECDLP.R973J0

/-- Exact reduction contract `ECDLP.R973J0.H1`: single-fold Crandall reduction modulo `p = M - c`
over `ℤ`, proved constructively with explicit quotient `q`. -/
theorem H1 {p M c q r : ℤ} (hp : p = M - c) :
    p ∣ ((q * M + r) - (q * c + r)) := by
  refine ⟨q, ?_⟩
  subst hp
  ring

/-- Universal `[CommRing R]` polynomial identity behind single-fold Crandall reduction. -/
theorem crandall_single_fold_commRing {R : Type*} [CommRing R] (M c q r : R) :
    (q * M + r) - (q * c + r) = (M - c) * q := by
  ring

/-- General `[CommRing R]` divisibility form of single-fold Crandall reduction. -/
theorem crandall_single_fold_dvd_commRing {R : Type*} [CommRing R] {p M c : R}
    (hp : p = M - c) (q r : R) :
    p ∣ ((q * M + r) - (q * c + r)) := by
  refine ⟨q, ?_⟩
  subst hp
  ring

/-- `Int.ModEq` congruence form: `q * M + r ≡ q * c + r [ZMOD p]`. -/
theorem crandall_single_fold_modeq {p M c q r : ℤ} (hp : p = M - c) :
    q * M + r ≡ q * c + r [ZMOD p] := by
  rw [Int.modEq_iff_dvd]
  exact dvd_sub_comm.mp (H1 (q := q) (r := r) hp)

/-- Arbitrary power-of-radix folding over any `[CommRing R]`: `p = M - c → p ∣ (M ^ n - c ^ n)`. -/
theorem crandall_pow_sub_dvd {R : Type*} [CommRing R] {p M c : R}
    (hp : p = M - c) (n : ℕ) :
    p ∣ (M ^ n - c ^ n) := by
  induction n with
  | zero =>
    refine ⟨0, ?_⟩
    ring
  | succ k ih =>
    obtain ⟨t, ht⟩ := ih
    refine ⟨M * t + c ^ k, ?_⟩
    calc
      M ^ (k + 1) - c ^ (k + 1) = M * (M ^ k - c ^ k) + (M - c) * c ^ k := by ring
      _ = M * (p * t) + p * c ^ k := by rw [ht, ← hp]
      _ = p * (M * t + c ^ k) := by ring

/-- High-radix single-fold reduction: `p = M - c → p ∣ ((q * M ^ n + r) - (q * c ^ n + r))`. -/
theorem crandall_high_radix_fold {p M c q r : ℤ} (hp : p = M - c) (n : ℕ) :
    p ∣ ((q * M ^ n + r) - (q * c ^ n + r)) := by
  obtain ⟨t, ht⟩ := crandall_pow_sub_dvd hp n
  refine ⟨q * t, ?_⟩
  linear_combination q * ht

/-- Executable Euclidean single-fold Crandall step: `foldStep M c x = (x / M) * c + x % M`. -/
def foldStep (M c x : ℤ) : ℤ :=
  (x / M) * c + x % M

/-- Single application of `foldStep M c` preserves residue modulo `p = M - c`. -/
theorem foldStep_dvd {p M c x : ℤ} (hp : p = M - c) :
    p ∣ (x - foldStep M c x) := by
  unfold foldStep
  have hdiv : M * (x / M) + x % M = x := Int.mul_ediv_add_emod x M
  have h1 : p ∣ (((x / M) * M + x % M) - ((x / M) * c + x % M)) := H1 hp
  have heq : (x / M) * M + x % M = x := by linear_combination hdiv
  rwa [heq] at h1

/-- Inductive `n`-fold Crandall reduction preserves residue modulo `p = M - c` for all `n : ℕ`. -/
theorem foldStep_iter_dvd {p M c : ℤ} (hp : p = M - c) (x : ℤ) (n : ℕ) :
    p ∣ (x - (foldStep M c)^[n] x) := by
  induction n with
  | zero =>
    simp
  | succ k ih =>
    rw [Function.iterate_succ_apply']
    have hstep : p ∣ ((foldStep M c)^[k] x - foldStep M c ((foldStep M c)^[k] x)) :=
      foldStep_dvd hp
    have hsum : p ∣ ((x - (foldStep M c)^[k] x) +
        ((foldStep M c)^[k] x - foldStep M c ((foldStep M c)^[k] x))) :=
      dvd_add ih hstep
    simpa [sub_add_sub_cancel] using hsum

/-- Single-step range bound: for `0 < M`, `0 ≤ c`, and `0 ≤ x < M ^ 2`,
`0 ≤ foldStep M c x` and `foldStep M c x < (c + 1) * M`. -/
theorem foldStep_bounds {M c x : ℤ} (hM : 0 < M) (hc : 0 ≤ c)
    (hx0 : 0 ≤ x) (hxM2 : x < M ^ 2) :
    0 ≤ foldStep M c x ∧ foldStep M c x < (c + 1) * M := by
  unfold foldStep
  have hq0 : 0 ≤ x / M := Int.ediv_nonneg hx0 hM.le
  have hr0 : 0 ≤ x % M := Int.emod_nonneg x hM.ne'
  have hrM : x % M < M := Int.emod_lt_of_pos x hM
  have hqM : x / M < M := by
    have hdiv : M * (x / M) + x % M = x := Int.mul_ediv_add_emod x M
    nlinarith
  refine ⟨by nlinarith, by nlinarith⟩

/-- Two-step Crandall carry bound `< 2 * p`: whenever `p = M - c`, `0 < M`, `0 ≤ c`,
`c ^ 2 + 2 * c < M`, and `0 ≤ x < M ^ 2`, applying `foldStep M c` twice yields `z ∈ [0, 2 * p)`. -/
theorem two_step_fold_lt_two_p {p M c x : ℤ}
    (hp : p = M - c) (hM : 0 < M) (hc : 0 ≤ c) (hsmall : c ^ 2 + 2 * c < M)
    (hx0 : 0 ≤ x) (hxM2 : x < M ^ 2) :
    0 ≤ (foldStep M c)^[2] x ∧ (foldStep M c)^[2] x < 2 * p := by
  obtain ⟨hy0, hyB⟩ := foldStep_bounds hM hc hx0 hxM2
  set y : ℤ := foldStep M c x
  change 0 ≤ foldStep M c y ∧ foldStep M c y < 2 * p
  unfold foldStep
  have hq0 : 0 ≤ y / M := Int.ediv_nonneg hy0 hM.le
  have hr0 : 0 ≤ y % M := Int.emod_nonneg y hM.ne'
  have hrM : y % M < M := Int.emod_lt_of_pos y hM
  have hdiv : M * (y / M) + y % M = y := Int.mul_ediv_add_emod y M
  have hq_le_c : y / M ≤ c := by
    by_contra hgt
    have hge : c + 1 ≤ y / M := by omega
    nlinarith
  refine ⟨by nlinarith, by nlinarith⟩

/-- End-to-end exact canonical residue theorem: if `0 ≤ z < 2 * p` and `p ∣ (x - z)`,
then a single conditional subtraction `if p ≤ z then z - p else z` equals `x % p`. -/
theorem canonical_cond_sub_eq_emod {p x z : ℤ}
    (hz0 : 0 ≤ z) (hz2p : z < 2 * p) (hdvd : p ∣ (x - z)) :
    (if p ≤ z then z - p else z) = x % p := by
  set w : ℤ := if p ≤ z then z - p else z
  have hw0 : 0 ≤ w := by
    dsimp [w]
    split_ifs <;> omega
  have hwp : w < p := by
    dsimp [w]
    split_ifs <;> omega
  have hzw : p ∣ (z - w) := by
    dsimp [w]
    split_ifs
    · refine ⟨1, ?_⟩; ring
    · refine ⟨0, ?_⟩; ring
  have hxw : p ∣ (x - w) := by
    have hsum := dvd_add hdvd hzw
    simpa [sub_add_sub_cancel] using hsum
  obtain ⟨k, hk⟩ := hxw
  have hx_eq : x = w + p * k := by linear_combination hk
  rw [hx_eq, Int.add_mul_emod_self_left, Int.emod_eq_of_lt hw0 hwp]

/-- Complete end-to-end Crandall reduction correctness: for every `x ∈ [0, M ^ 2)` with
`p = M - c`, `0 < M`, `0 ≤ c`, and `c ^ 2 + 2 * c < M`, two `foldStep` iterations followed
by one conditional subtraction by `p` equal `x % p`. -/
theorem crandall_two_step_canonical {p M c x : ℤ}
    (hp : p = M - c) (hM : 0 < M) (hc : 0 ≤ c) (hsmall : c ^ 2 + 2 * c < M)
    (hx0 : 0 ≤ x) (hxM2 : x < M ^ 2) :
    (if p ≤ (foldStep M c)^[2] x then (foldStep M c)^[2] x - p else (foldStep M c)^[2] x) =
      x % p := by
  obtain ⟨hz0, hz2p⟩ := two_step_fold_lt_two_p hp hM hc hsmall hx0 hxM2
  have hdvd : p ∣ (x - (foldStep M c)^[2] x) := foldStep_iter_dvd hp x 2
  exact canonical_cond_sub_eq_emod hz0 hz2p hdvd

end ECDLP.R973J0
