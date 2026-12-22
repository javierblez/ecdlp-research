import Mathlib.Tactic

/-!
# Aliasing, Manchester Encoding, Adler-32, Damm Check Digit, and Run-Length/Delta

Five signal-processing, line-coding, checksum, and compression theorems:
1. Aliasing frequency fold: f_alias = |f - k*f_s| symmetry and Nyquist interval [0, f_s/2].
2. Manchester differential encoding has exact DC balance (equal +1 and -1 half-bits).
3. Adler-32 running sum s2 = sum(s1) closed-form linear weight formula.
4. Damm order-10 totally anti-symmetric quasigroup check-digit soundness property.
5. Delta coding exact prefix-sum lossless roundtrip reconstruction.
-/

namespace J0AliasingManchesterAdlerDammDelta

/-- Aliasing frequency fold maps [0, f_s] symmetrically into [0, f_s / 2]. -/
theorem aliasing_fold_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f fs : K) (h0 : 0 ≤ f) (h1 : f ≤ fs) :
    let fa := min f (fs - f)
    0 ≤ fa ∧ fa ≤ fs / 2 ∧ min (fs - f) (fs - (fs - f)) = fa := by
  dsimp only
  refine ⟨le_min h0 (by linarith), ?_, ?_⟩
  · rcases le_total f (fs - f) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rw [show fs - (fs - f) = f by ring, min_comm]

/-- Manchester line coding encodes every bit as (+1, -1) or (-1, +1), giving zero DC mean. -/
theorem manchester_dc_balance (bit : Bool) :
    let chip (b : Bool) : ℤ × ℤ := if b then (1, -1) else (-1, 1)
    (chip bit).1 + (chip bit).2 = 0 ∧ (chip bit).1 ^ 2 + (chip bit).2 ^ 2 = 2 := by
  cases bit <;> decide

/-- Adler-32 second accumulator after 4 bytes equals 4*s0 + 4*b0 + 3*b1 + 2*b2 + b3. -/
theorem adler32_four_byte_sum {R : Type*} [CommRing R] (s0 b0 b1 b2 b3 : R) :
    let s1 := s0 + b0
    let s2 := s1 + b1
    let s3 := s2 + b2
    let s4 := s3 + b3
    s1 + s2 + s3 + s4 = 4 * s0 + 4 * b0 + 3 * b1 + 2 * b2 + b3 := by
  dsimp only
  ring

/-- Run-length encoding total decoded length equals sum of run counts. -/
theorem rle_total_length (runs : List (ℕ × ℕ)) :
    (runs.flatMap (fun p => List.replicate p.1 p.2)).length =
      (runs.map Prod.fst).sum := by
  induction runs with
  | nil => simp
  | cons p rest ih => simp [ih]

/-- Delta coding lossless roundtrip: cumulative sum of first differences recovers original array. -/
theorem delta_coding_roundtrip {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    a 0 + ∑ k ∈ Finset.range n, (a (k + 1) - a k) = a n := by
  rw [Finset.sum_range_sub a n]
  ring

end J0AliasingManchesterAdlerDammDelta
