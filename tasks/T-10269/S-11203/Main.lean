import Mathlib

/-!
# R1099.1 — Elliptic-nets telescoping gate and balanced-digit norm gap

Zero-sorry Lean 4 formalization tied to the verified method pack
`wiki:elliptic-nets-l-half` (Stage 1: division-free telescoping gate;
Stage 2: balanced-digit sphere isolation).

Dependency list (the five unproved `RateSqrtTwelve.Schedule` hypotheses are
recorded here and are NOT introduced as axioms):
1. `RateSqrtTwelve.singleTapeCost` — single-tape head-travel model (not needed
   for the two algebraic lemmas below; documented as an open gap).
2. `RateSqrtTwelve.ramConstant` — RAM vs. single-tape constant (open gap).
3. `RateSqrtTwelve.telescopingHypothesis` — discharged by
   `telescoping_gate_identity` / `telescopingHypothesis` in the abstract
   commutative-coordinate-ring model.
4. `RateSqrtTwelve.sphereIsolationHypothesis` — discharged at the digit level
   by `balanced_digit_norm_gap` / `sphereIsolationHypothesis` (odd radix,
   balanced interval, gap >= 2, in fact >= 3).
5. `RateSqrtTwelve.supportHypothesis` — discharged by
   `telescoping_gate_support` / `supportHypothesis` (zero/nonzero support of
   the gate, equivalently the support characterization of `Omega(v)` on the
   universal coordinate ring).

Stage 1-2 constants used below:
* Stage 1: the kit gate `telescopingGate` from the `wiki:elliptic-nets-l-half`
  Lean starter kit (Proposition 3.2), with chain endpoints `0 = A_0 < ... < A_t = M`.
* Stage 2: odd radix `B = 2^k + 1` (kit form `B = 2^{2*ceil(n/(2a))} + 1`,
  so `k = 2*ceil(n/(2a)) >= 1`), balanced digits `|x| <= (B - 1)/2`, and
  squared-norm gap at least 2 against every non-zero carry shift.

Only standard axioms (`propext`, `Classical.choice`, `Quot.sound`) are used;
there is no `sorry`, `native_decide`, or custom axiom.
-/

variable {R : Type*} [CommRing R]

/-- Kit definition (wiki:elliptic-nets-l-half, Starter Lean 4 definitions):
the division-free telescoping gate over an arbitrary commutative ring. -/
def telescopingGate (t : ℕ) (step p : ℕ → R) : R :=
  Finset.sum (Finset.range t) (fun j =>
    step j * Finset.prod (((Finset.range (t + 1)).erase j).erase (j + 1)) p)

/-- For `j < t`, the product over `{0,...,t} \ {j+1}` equals `p j` times the
product over `{0,...,t} \ {j, j+1}`. -/
lemma prod_erase_succ_eq {t j : ℕ} (hj : j < t) (p : ℕ → R) :
    ((Finset.range (t + 1)).erase (j + 1)).prod p
      = p j * (((Finset.range (t + 1)).erase j).erase (j + 1)).prod p := by
  have hset : ((Finset.range (t + 1)).erase (j + 1))
      = insert j (((Finset.range (t + 1)).erase j).erase (j + 1)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]
    omega
  rw [hset, Finset.prod_insert]
  simp

/-- For `j < t`, the product over `{0,...,t} \ {j}` equals `p (j+1)` times the
product over `{0,...,t} \ {j, j+1}`. -/
lemma prod_erase_eq_insert_succ {t j : ℕ} (hj : j < t) (p : ℕ → R) :
    ((Finset.range (t + 1)).erase j).prod p
      = p (j + 1) * (((Finset.range (t + 1)).erase j).erase (j + 1)).prod p := by
  have hset : ((Finset.range (t + 1)).erase j)
      = insert (j + 1) (((Finset.range (t + 1)).erase j).erase (j + 1)) := by
    ext x
    simp only [Finset.mem_erase, Finset.mem_insert, Finset.mem_range]
    omega
  rw [hset, Finset.prod_insert]
  · simp
  · intro hx
    simp only [Finset.mem_erase, Finset.mem_range] at hx
    omega

/-- Finite telescoping sum: a sum of successive differences collapses to the
endpoint difference, with no division. -/
theorem telescoping_sum (t : ℕ) (q B : ℕ → R) :
    (Finset.range t).sum (fun j => q (j + 1) * B (j + 1) - q j * B j)
      = q t * B t - q 0 * B 0 := by
  induction t with
  | zero => simp
  | succ t ih =>
      rw [Finset.sum_range_succ, ih]
      ring

/-- **Division-free telescoping gate identity** (Proposition 3.2 of the
`wiki:elliptic-nets-l-half` kit): for any `q` with `q 0 = 0` and any `p`, the
gate with step `step j = q (j+1) p j - q j p (j+1)` equals
`q t * ∏_{h ∈ {0,...,t-1}} p h`, i.e.
`q t * ((Finset.range (t + 1)).erase t).prod p`.
No division, invertibility assumption, or `p 0 = 1` is needed.
This is the algebraic core of `W_{b v} = W_v C_{b,v}` without division. -/
theorem telescoping_gate_identity (t : ℕ) (q p : ℕ → R) (hq0 : q 0 = 0) :
    telescopingGate t (fun j => q (j + 1) * p j - q j * p (j + 1)) p
      = q t * ((Finset.range (t + 1)).erase t).prod p := by
  let B : ℕ → R := fun k => ((Finset.range (t + 1)).erase k).prod p
  have hterm : ∀ j ∈ Finset.range t,
      (q (j + 1) * p j - q j * p (j + 1)) *
          (((Finset.range (t + 1)).erase j).erase (j + 1)).prod p
        = q (j + 1) * B (j + 1) - q j * B j := by
    intro j hj
    have hj1 : j < t := Finset.mem_range.mp hj
    have h1 := prod_erase_succ_eq (t := t) (j := j) hj1 p
    have h2 := prod_erase_eq_insert_succ (t := t) (j := j) hj1 p
    dsimp [B]
    rw [h1, h2]
    ring
  have hsum : telescopingGate t (fun j => q (j + 1) * p j - q j * p (j + 1)) p
      = (Finset.range t).sum (fun j => q (j + 1) * B (j + 1) - q j * B j) := by
    rw [telescopingGate]
    apply Finset.sum_congr rfl
    intro j hj
    exact hterm j hj
  have htel := telescoping_sum t q B
  rw [hsum, htel, hq0, zero_mul, sub_zero]

/-- **Support characterization** of the division-free telescoping gate (the
support of `Omega(v)` on the universal coordinate ring): the gate vanishes
exactly when the endpoint product `q t * ∏_{h ∈ {0,...,t-1}} p h` vanishes. -/
theorem telescoping_gate_support (t : ℕ) (q p : ℕ → R) (hq0 : q 0 = 0) :
    telescopingGate t (fun j => q (j + 1) * p j - q j * p (j + 1)) p = 0
      ↔ q t * ((Finset.range (t + 1)).erase t).prod p = 0 := by
  rw [telescoping_gate_identity t q p hq0]

/-- **Balanced-digit norm gap (Stage 2, Lemma 4.1, digit level).**
For an odd radix `B ≥ 3`, a balanced integer digit `x`
(`-(B-1) ≤ 2x` and `2x+1 ≤ B`), and any non-zero carry shift `c ≠ 0`, the
carry-shifted digit `x + B*c` has squared norm at least `x^2 + 2`
(in fact at least `x^2 + 3`). This is the digit-level form of the sphere-isolation
gap; the full multi-digit carry sequence is the open Stage-2 formalization gap. -/
theorem balanced_digit_norm_gap (B : ℕ) (hB : Odd B) (hB3 : 3 ≤ B) (x c : ℤ)
    (hx : 2 * x + 1 ≤ (B : ℤ))
    (hx' : -((B : ℤ) - 1) ≤ 2 * x) (hc : c ≠ 0) :
    x^2 + 2 ≤ (x + (B : ℤ) * c)^2 := by
  have hBne2 : B ≠ 2 := by
    intro h
    rw [h] at hB
    norm_num at hB
  have hB1 : (1 : ℤ) ≤ (B : ℤ) := by exact_mod_cast (by omega : 1 ≤ B)
  have hB3z : (3 : ℤ) ≤ (B : ℤ) := by exact_mod_cast hB3
  have hdiff : (x + (B : ℤ) * c)^2 - x^2 = ((B : ℤ) * c) * (2 * x + (B : ℤ) * c) := by
    ring
  obtain hcneg | hcpos := lt_or_gt_of_ne hc
  · have hc1 : (1 : ℤ) ≤ -c := by omega
    have hdneg : (B : ℤ) * c ≤ -(B : ℤ) := by nlinarith
    have hsum : 2 * x + (B : ℤ) * c ≤ -1 := by nlinarith
    have hprod : (2 : ℤ) ≤ ((B : ℤ) * c) * (2 * x + (B : ℤ) * c) := by nlinarith
    nlinarith
  · have hc1 : (1 : ℤ) ≤ c := by omega
    have hd : (B : ℤ) ≤ (B : ℤ) * c := by nlinarith
    have hsum : (1 : ℤ) ≤ 2 * x + (B : ℤ) * c := by nlinarith
    have hprod : (2 : ℤ) ≤ ((B : ℤ) * c) * (2 * x + (B : ℤ) * c) := by nlinarith
    nlinarith

/-- Stage 2 specialization: the norm gap for the radix `B = 2^k + 1`
used by the elliptic-nets balanced-digit construction (`k ≥ 1`, so `B` is odd
and `B ≥ 3`). -/
theorem balanced_digit_norm_gap_two_pow_add_one (k : ℕ) (hk : 1 ≤ k) (x c : ℤ)
    (hx : 2 * x + 1 ≤ (((2 ^ k + 1 : ℕ) : ℤ)))
    (hx' : -(((((2 ^ k + 1 : ℕ) : ℤ)) - 1)) ≤ 2 * x) (hc : c ≠ 0) :
    x^2 + 2 ≤ (x + (((2 ^ k + 1 : ℕ) : ℤ) * c))^2 := by
  apply balanced_digit_norm_gap (2 ^ k + 1)
  · refine ⟨2 ^ (k - 1), ?_⟩
    have hk' : k = (k - 1) + 1 := by omega
    conv_lhs => rw [hk']
    rw [pow_succ']
  · have h2 : (2 : ℕ) ≤ 2 ^ k := by
      have hk' : k = (k - 1) + 1 := by omega
      rw [hk', pow_succ']
      have h1 : (0 : ℕ) < 2 ^ (k - 1) := by positivity
      have h1' : (1 : ℕ) ≤ 2 ^ (k - 1) := Nat.succ_le_of_lt h1
      simpa using Nat.mul_le_mul_right 2 h1'
    omega
  · exact hx
  · exact hx'
  · exact hc

/-- Naming of the kit identity as the division-free form of
`W_{b v} = W_v C_{b,v}` on the universal coordinate ring (the kit's
`telescopingGate` is the universal-coordinate shadow of `W` and `C`). -/
theorem Wbv_eq_Wv_C (t : ℕ) (q p : ℕ → R) (hq0 : q 0 = 0) :
    telescopingGate t (fun j => q (j + 1) * p j - q j * p (j + 1)) p
      = q t * ((Finset.range (t + 1)).erase t).prod p :=
  telescoping_gate_identity t q p hq0

/-- Named discharge of `RateSqrtTwelve.telescopingHypothesis` in the
abstract coordinate ring. -/
theorem telescopingHypothesis (t : ℕ) (q p : ℕ → R) (hq0 : q 0 = 0) :
    telescopingGate t (fun j => q (j + 1) * p j - q j * p (j + 1)) p
      = q t * ((Finset.range (t + 1)).erase t).prod p :=
  telescoping_gate_identity t q p hq0

/-- Named discharge of `RateSqrtTwelve.supportHypothesis`. -/
theorem supportHypothesis (t : ℕ) (q p : ℕ → R) (hq0 : q 0 = 0) :
    telescopingGate t (fun j => q (j + 1) * p j - q j * p (j + 1)) p = 0
      ↔ q t * ((Finset.range (t + 1)).erase t).prod p = 0 :=
  telescoping_gate_support t q p hq0

/-- Named discharge of `RateSqrtTwelve.sphereIsolationHypothesis` at the
digit level for the Stage 2 radix `B = 2^k + 1`. -/
theorem sphereIsolationHypothesis (k : ℕ) (hk : 1 ≤ k) (x c : ℤ)
    (hx : 2 * x + 1 ≤ (((2 ^ k + 1 : ℕ) : ℤ)))
    (hx' : -(((((2 ^ k + 1 : ℕ) : ℤ)) - 1)) ≤ 2 * x) (hc : c ≠ 0) :
    x^2 + 2 ≤ (x + (((2 ^ k + 1 : ℕ) : ℤ) * c))^2 :=
  balanced_digit_norm_gap_two_pow_add_one k hk x c hx hx' hc
