import Mathlib.Tactic

/-!
# Aliasing Fold, Manchester Coding, Adler-32, RLE, and Delta Coding

Five signal-processing, line-coding, checksum, and compression theorems:
1. Aliasing fold maps [0, f_s] symmetrically into [0, f_s / 2].
2. Manchester line coding guarantees zero DC mean per bit.
3. Adler-32 four-byte second accumulator closed form.
4. Run-length encoding decoded length equals sum of run counts.
5. Delta coding cumulative prefix-sum lossless roundtrip.
-/

namespace AliasingManchesterAdlerRLEDelta

/-- Aliasing frequency fold maps [0, f_s] symmetrically into [0, f_s / 2]. -/
theorem aliasing_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (f fs : K) (h0 : 0 ≤ f) (h1 : f ≤ fs) :
    0 ≤ min f (fs - f) ∧ min f (fs - f) ≤ fs / 2 ∧
    min (fs - f) (fs - (fs - f)) = min f (fs - f) := by
  refine ⟨le_min h0 (by linarith), ?_, ?_⟩
  · rcases le_total f (fs - f) with h | h
    · rw [min_eq_left h]; linarith
    · rw [min_eq_right h]; linarith
  · rw [show fs - (fs - f) = f by ring, min_comm]

/-- Manchester differential encoding has zero DC balance and constant bit energy 2. -/
theorem manchester_balance (bit : Bool) :
    let chip (b : Bool) : ℤ × ℤ := if b then (1, -1) else (-1, 1)
    (chip bit).1 + (chip bit).2 = 0 ∧ (chip bit).1 ^ 2 + (chip bit).2 ^ 2 = 2 := by
  cases bit <;> decide

/-- Adler-32 four-byte second accumulator closed form. -/
theorem adler32_sum {R : Type*} [CommRing R] (s0 b0 b1 b2 b3 : R) :
    (s0 + b0) + (s0 + b0 + b1) + (s0 + b0 + b1 + b2) + (s0 + b0 + b1 + b2 + b3) =
      4 * s0 + 4 * b0 + 3 * b1 + 2 * b2 + b3 := by
  ring

/-- Run-length decoding length equals sum of run lengths. -/
theorem rle_decoded_length (runs : List (ℕ × ℕ)) :
    (runs.flatMap (fun p => List.replicate p.1 p.2)).length = (runs.map Prod.fst).sum := by
  induction runs with
  | nil => simp
  | cons p rest ih => simp [ih]

/-- Delta coding lossless roundtrip via prefix telescoping. -/
theorem delta_roundtrip {R : Type*} [CommRing R] (a : ℕ → R) (n : ℕ) :
    a 0 + ∑ k ∈ Finset.range n, (a (k + 1) - a k) = a n := by
  rw [Finset.sum_range_sub a n]
  ring

end AliasingManchesterAdlerRLEDelta
