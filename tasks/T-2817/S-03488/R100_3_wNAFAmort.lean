import Mathlib

namespace R100_3_wNAFAmort

/-- Precomputation amortization for `wNAF`: if precomputing the `2^(w-2)` odd-multiple table
costs `T_pre` and each scalar multiplication saves `A_bin - A_wnaf > 0` additions, then across
`k` scalar multiplications `T_pre + k * A_wnaf < k * A_bin` whenever `T_pre < k * (A_bin - A_wnaf)`. -/
theorem wnaf_precomp_amortization (k : ℕ) (T_pre A_wnaf A_bin : ℚ)
    (hamort : T_pre < (k : ℚ) * (A_bin - A_wnaf)) :
    T_pre + (k : ℚ) * A_wnaf < (k : ℚ) * A_bin := by
  linarith

end R100_3_wNAFAmort
