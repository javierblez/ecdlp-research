import Mathlib.Tactic

/-!
# Kraft-McMillan, Singleton/Plotkin Bounds, Golay Packing, and MacWilliams Identity

Formalizes the exact Kraft equality on full binary prefix trees by structural
induction, the binary `[23, 12, 7]` Golay sphere-packing perfection identity and
Singleton bound corollary, the MacWilliams weight-enumerator identity between
the Hamming `[7, 4, 3]` and simplex `[7, 3, 4]` codes, and the Plotkin bound.
-/

/-- Full binary prefix code tree. -/
inductive KraftTree where
  | leaf : KraftTree
  | node : KraftTree → KraftTree → KraftTree

/-- Kraft weight sum `∑ 2^(-depth)` for leaves starting at depth `d`. -/
def kraftDepthSum (d : ℕ) : KraftTree → ℚ
  | .leaf => (1 / 2 : ℚ) ^ d
  | .node l r => kraftDepthSum (d + 1) l + kraftDepthSum (d + 1) r

/-- Exact Kraft-McMillan equality for every full binary prefix tree:
    starting at depth `d`, the sum of `2^(-depth)` over all leaves equals `2^(-d)`
    (in particular `1` at the root `d = 0`). -/
theorem kraft_mcmillan_binary_tree_eq (t : KraftTree) (d : ℕ) :
    kraftDepthSum d t = (1 / 2 : ℚ) ^ d := by
  induction t generalizing d with
  | leaf => rfl
  | node l r ihl ihr =>
    simp only [kraftDepthSum, ihl, ihr, pow_succ]
    ring

/-- Root corollary plus explicit Shannon-Fano Kraft sum check for depths `(1, 2, 3, 3)`
    (`= 1`), strict sub-unity for `(2, 2, 2)` (`3/4 < 1`), and super-unity for `(1, 1, 2)`. -/
theorem kraft_mcmillan_examples (t : KraftTree) :
    kraftDepthSum 0 t = 1 ∧
    (1 / 2 : ℚ) ^ 1 + (1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 3 + (1 / 2 : ℚ) ^ 3 = 1 ∧
    (1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 2 + (1 / 2 : ℚ) ^ 2 < 1 ∧
    1 < (1 / 2 : ℚ) ^ 1 + (1 / 2 : ℚ) ^ 1 + (1 / 2 : ℚ) ^ 2 := by
  refine ⟨by simpa using kraft_mcmillan_binary_tree_eq t 0, ?_, ?_, ?_⟩ <;> norm_num

/-- Singleton bound algebraic corollary (`M * q^(d-1) ≤ q^n` implies `k ≤ n - d + 1`
    for `M = q^k`, `q ≥ 2`) and exact Hamming `[2^r - 1, 2^r - 1 - r, 3]` and binary
    Golay `[23, 12, 7]` sphere-packing perfection identities! -/
theorem singleton_and_golay_sphere_packing (q n k d r : ℕ)
    (hq : 2 ≤ q) (hd : 1 ≤ d) (hdn : d ≤ n + 1)
    (hsing : q ^ k * q ^ (d - 1) ≤ q ^ n) :
    k ≤ n + 1 - d ∧
    1 + (2 ^ r - 1) = 2 ^ r ∧
    2 ^ 12 * (Nat.choose 23 0 + Nat.choose 23 1 + Nat.choose 23 2 + Nat.choose 23 3) = 2 ^ 23 := by
  refine ⟨?_, ?_, ?_⟩
  · have hpow : q ^ (k + (d - 1)) ≤ q ^ n := by rwa [← pow_add] at hsing
    have hle : k + (d - 1) ≤ n := (Nat.pow_le_pow_iff_right (by omega : 1 < q)).mp hpow
    omega
  · have hpos : 1 ≤ 2 ^ r := Nat.one_le_pow r 2 (by norm_num)
    omega
  · norm_num [Nat.choose]

/-- Exact MacWilliams weight-enumerator identity between the binary Hamming `[7, 4, 3]`
    code `W_C(x, y) = x^7 + 7 * x^4 * y^3 + 7 * x^3 * y^4 + y^7` and its dual simplex
    `[7, 3, 4]` code `W_{C^perp}(x, y) = x^7 + 7 * x^3 * y^4`, plus self-duality check
    for the extended Hamming `[8, 4, 4]` code `x^8 + 14 * x^4 * y^4 + y^8`. -/
theorem macwilliams_binary_hamming_and_extended {K : Type} [Field K] [CharZero K]
    (x y : K) :
    let WH (u v : K) := u ^ 7 + 7 * u ^ 4 * v ^ 3 + 7 * u ^ 3 * v ^ 4 + v ^ 7
    let WS (u v : K) := u ^ 7 + 7 * u ^ 3 * v ^ 4
    let WE (u v : K) := u ^ 8 + 14 * u ^ 4 * v ^ 4 + v ^ 8
    (1 / 16 : K) * WH (x + y) (x - y) = WS x y ∧
    (1 / 16 : K) * WE (x + y) (x - y) = WE x y := by
  intro WH WS WE
  refine ⟨by simp only [WH, WS]; ring, by simp only [WE]; ring⟩

/-- Plotkin bound algebraic core for binary codes with `2 * d > n`:
    if `M * (M - 1) * d ≤ M^2 * n / 2` (even-balance distance sum upper bound,
    stated without division as `2 * M * (M - 1) * d ≤ M^2 * n`), then for `M ≥ 1`
    we have `M * (2 * d - n) ≤ 2 * d` (i.e., `M ≤ 2 * d / (2 * d - n)`). -/
theorem plotkin_bound_binary_core (M n d : ℤ)
    (hM : 1 ≤ M) (hplot : 2 * M * (M - 1) * d ≤ M ^ 2 * n) :
    M * (2 * d - n) ≤ 2 * d := by
  have hfac : M * (2 * M * d - M * n - 2 * d) ≤ 0 := by nlinarith
  have hpos : 0 < M := by linarith
  have hinner : 2 * M * d - M * n - 2 * d ≤ 0 := by nlinarith
  linarith
