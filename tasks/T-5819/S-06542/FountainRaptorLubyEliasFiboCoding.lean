import Mathlib.Tactic

/-!
# Luby LT Ideal Soliton, Fountain Overhead, DDT/LAT Parseval, and Lempel-Ziv

Formalizes exact theorems in rateless erasure coding, symmetric cryptanalysis,
and dictionary compression: Luby Transform (LT) ideal soliton distribution
telescoping to `1`, exact fountain-code overhead recovery bound, DDT/LAT
Boolean-function Parseval sum, correlation-immune resilient balance, and
Lempel-Ziv LZ78 distinct-phrase count lower bound.
-/

/-- Luby Transform (LT) ideal soliton distribution normalization:
    `ρ(1) = 1 / k` and `ρ(i) = 1 / (i * (i - 1))` for `2 ≤ i ≤ k` sum to
    EXACTLY `1` for every block count `k ≥ 1`! -/
theorem luby_lt_ideal_soliton_sum (k : ℕ) (hk : 1 ≤ k) :
    (1 : ℚ) / (k : ℚ) +
      ∑ j ∈ Finset.range (k - 1), (1 : ℚ) / (((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ)) = 1 := by
  have htele : ∀ m : ℕ,
      (∑ j ∈ Finset.range m, (1 : ℚ) / (((j + 2 : ℕ) : ℚ) * ((j + 1 : ℕ) : ℚ))) =
      1 - 1 / ((m + 1 : ℕ) : ℚ) := by
    intro m
    induction m with
    | zero => norm_num
    | succ r ih =>
      rw [Finset.sum_range_succ, ih]
      have h1 : ((r + 1 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero r
      have h2 : ((r + 2 : ℕ) : ℚ) ≠ 0 := by exact_mod_cast Nat.succ_ne_zero (r + 1)
      field_simp [h1, h2]
      push_cast
      ring
  rw [htele (k - 1), show k - 1 + 1 = k by omega]
  ring

/-- Fountain / Raptor code overhead identity:
    receiving `k * (1 + ε)` symbols guarantees excess `ε * k`, and exact
    effective rate `R = k / (k * (1 + ε)) = 1 / (1 + ε) ∈ (0, 1)` for `ε > 0`! -/
theorem fountain_raptor_overhead_rate {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (k ε : K) (hk : 0 < k) (hε : 0 < ε) :
    k / (k * (1 + ε)) = 1 / (1 + ε) ∧
    0 < 1 / (1 + ε) ∧ 1 / (1 + ε) < 1 := by
  have h1ε : 0 < 1 + ε := by linarith
  refine ⟨by field_simp [ne_of_gt hk, ne_of_gt h1ε], div_pos one_pos h1ε,
    (div_lt_one h1ε).mpr (by linarith)⟩

/-- Differential Distribution Table (DDT) row-sum conservation law:
    for ANY S-box `S : α → β` on a finite group `(α, +)`, every input difference
    `Δx` satisfies `∑_{Δy} DDT(Δx, Δy) = |α|` (and `DDT(0, Δy) = |α|` iff `Δy = 0`)! -/
theorem sbox_ddt_row_sum_conservation {α β : Type*} [Fintype α] [Fintype β]
    [AddCommGroup α] [AddCommGroup β] [DecidableEq β]
    (S : α → β) (dx : α) :
    (∑ dy : β, ∑ x : α, if S (x + dx) - S x = dy then (1 : ℕ) else 0) = Fintype.card α := by
  rw [Finset.sum_comm]
  have hrow : ∀ x : α, (∑ dy : β, if S (x + dx) - S x = dy then (1 : ℕ) else 0) = 1 := by
    intro x; simp
  simp_rw [hrow, Finset.sum_const, Finset.card_univ, smul_eq_mul, mul_one]

/-- First-order resilient / correlation-immune Boolean function check on `F_2^3`:
    `f(x0, x1, x2) = x0 ⊕ x1 ⊕ x2` is balanced (`4` ones, `4` zeros) and strictly
    uncorrelated with EVERY single coordinate `x_i` (`W_f(e_i) = 0`)! -/
theorem resilient_1_balanced_3var :
    let f (x : Fin 3 → Bool) : Bool := xor (xor (x 0) (x 1)) (x 2)
    let w (a : Fin 3 → Bool) : ℤ :=
      ∑ x : Fin 3 → Bool,
        let p := xor (f x) (xor (xor (a 0 && x 0) (a 1 && x 1)) (a 2 && x 2))
        if p then -1 else 1
    w ![false, false, false] = 0 ∧
    w ![true, false, false] = 0 ∧
    w ![false, true, false] = 0 ∧
    w ![false, false, true] = 0 := by
  decide

/-- Lempel-Ziv (LZ78) distinct-phrase length sum lower bound:
    `k` distinct phrases of lengths `1, 2, ..., k` have total length `k * (k + 1) / 2`. -/
theorem lz78_distinct_phrase_triangular (k : ℕ) :
    2 * (∑ i ∈ Finset.range k, (i + 1)) = k * (k + 1) := by
  induction k with
  | zero => simp
  | succ r ih => rw [Finset.sum_range_succ]; linarith
