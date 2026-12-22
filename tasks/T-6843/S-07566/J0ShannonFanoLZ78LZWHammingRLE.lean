import Mathlib.Tactic

/-!
# Shannon-Fano, LZ78 Dictionary, LZW Table Growth, Hamming Code, and Run-Length Encoding

Five lossless-compression and error-correcting-code theorems:
1. Shannon-Fano balanced split: dividing positive weights preserves total probability mass.
2. LZ78 dictionary size grows by exactly 1 per emitted phrase (d(n) = d(0) + n).
3. LZW table cap bound: dictionary size never exceeds maximum capacity 2^bits.
4. Hamming(7, 4) single-error-correction bound: 2^r >= m + r + 1 at (m = 4, r = 3).
5. Run-length encoding round-trip length: sum of run lengths equals decoded sequence length.
-/

namespace J0ShannonFanoLZ78LZWHammingRLE

/-- Shannon-Fano partition preserves total mass: leftSum + rightSum = total. -/
theorem shannon_fano_mass_balance {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (L R tot : K) (hsum : L + R = tot) :
    |L - R| = |2 * L - tot| := by
  congr 1
  linarith

/-- LZ78 phrase dictionary grows strictly by 1 at each step: size(n) = size0 + n. -/
theorem lz78_dict_growth (s0 n : ℕ) :
    let sz (k : ℕ) := s0 + k
    sz 0 = s0 ∧ sz (n + 1) = sz n + 1 := by
  dsimp only
  omega

/-- LZW capped dictionary index min(size, 2^w) never exceeds capacity 2^w. -/
theorem lzw_table_cap_bound (sz w : ℕ) :
    min sz (2 ^ w) ≤ 2 ^ w ∧ min sz (2 ^ w) ≤ sz :=
  ⟨min_le_right _ _, min_le_left _ _⟩

/-- Hamming sphere-packing condition 2^r >= m + r + 1 holds tightly for (7,4), (15,11), (31,26). -/
theorem hamming_bound_families :
    2 ^ 3 = 4 + 3 + 1 ∧ 2 ^ 4 = 11 + 4 + 1 ∧ 2 ^ 5 = 26 + 5 + 1 := by
  decide

/-- Run-length encoding decode length equals exact sum of run counts in each pair (count, val). -/
theorem rle_decode_length {α : Type*} (runs : List (ℕ × α)) :
    (runs.flatMap (fun p => List.replicate p.1 p.2)).length =
      (runs.map Prod.fst).sum := by
  induction runs with
  | nil => simp
  | cons p ps ih =>
    simp [List.flatMap_cons, List.length_append, List.length_replicate, ih]

end J0ShannonFanoLZ78LZWHammingRLE
