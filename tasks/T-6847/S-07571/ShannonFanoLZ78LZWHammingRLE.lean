import Mathlib.Tactic

/-!
# Shannon-Fano, LZ78 Dictionary, LZW Table Growth, Hamming Code, and Run-Length Encoding

Five lossless-compression and error-correcting-code theorems:
1. Shannon-Fano mass balance.
2. LZ78 dictionary linear growth.
3. LZW capped dictionary bound.
4. Hamming sphere-packing tight families.
5. Run-length encoding decode length identity.
-/

namespace ShannonFanoLZ78LZWHammingRLE

theorem shannon_fano_balance {K : Type*} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (L R tot : K) (hsum : L + R = tot) :
    |L - R| = |2 * L - tot| := by
  congr 1; linarith

theorem lz78_growth (s0 n : ℕ) :
    (s0 + 0 = s0) ∧ (s0 + (n + 1) = (s0 + n) + 1) := by
  omega

theorem lzw_cap_bound (sz w : ℕ) :
    min sz (2 ^ w) ≤ 2 ^ w ∧ min sz (2 ^ w) ≤ sz :=
  ⟨min_le_right _ _, min_le_left _ _⟩

theorem hamming_tight :
    2 ^ 3 = 4 + 3 + 1 ∧ 2 ^ 4 = 11 + 4 + 1 ∧ 2 ^ 5 = 26 + 5 + 1 := by
  decide

theorem rle_length {α : Type*} (runs : List (ℕ × α)) :
    (runs.flatMap (fun p => List.replicate p.1 p.2)).length =
      (runs.map Prod.fst).sum := by
  induction runs with
  | nil => simp
  | cons p ps ih => simp [List.flatMap_cons, List.length_append, List.length_replicate, ih]

end ShannonFanoLZ78LZWHammingRLE
