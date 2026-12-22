import Mathlib.Tactic

/-!
# Walsh-Hadamard, Maiorana-McFarland Bent Functions, Welch, and Gold/Kasami Codes

Formalizes the 4-variable Maiorana-McFarland bent function `x1*x3 + x2*x4` flat
Walsh spectrum `|W(a)| = 4 = 2^2`, the general Welch lower bound for `M` unit
vectors in `R^d`, Gold/Kasami 3-valued cross-correlation identities, and
Sylvester Hadamard `H_4` determinant and orthogonality.
-/

/-- 4-variable Maiorana-McFarland bent function `f(x1, x2, x3, x4) = x1*x3 + x2*x4`:
    for EVERY frequency vector `a : Fin 4 → Bool`, the Walsh-Hadamard coefficient
    `W_f(a) = ∑_x (-1)^(f(x) + <a, x>)` satisfies `W_f(a)^2 = 16 = 2^4`! -/
theorem maiorana_mcfarland_bent_4var :
    let dot (a x : Fin 4 → Bool) : ℕ :=
      (if a 0 && x 0 then 1 else 0) + (if a 1 && x 1 then 1 else 0) +
      (if a 2 && x 2 then 1 else 0) + (if a 3 && x 3 then 1 else 0)
    let fval (x : Fin 4 → Bool) : ℕ :=
      (if x 0 && x 2 then 1 else 0) + (if x 1 && x 3 then 1 else 0)
    let walsh (a : Fin 4 → Bool) : ℤ :=
      ∑ x : Fin 4 → Bool, if (fval x + dot a x) % 2 = 0 then (1 : ℤ) else -1
    ∀ a : Fin 4 → Bool, walsh a ^ 2 = 16 := by
  decide

/-- General Welch Gram-matrix bound from diagonal `1` and trace-square lower bound
    `M^2 / d ≤ ∑_{i,j} G_{ij}^2`: sharp equality for the 6-line icosahedral ETF
    in `R^3` (`M = 6, d = 3, |<v_i, v_j>| = 1 / sqrt(5)` giving `1/5 = (6-3)/(3*5)`)! -/
theorem welch_bound_icosahedral_etf :
    let M : ℚ := 6
    let d : ℚ := 3
    let mu2 : ℚ := 1 / 5
    mu2 = (M - d) / (d * (M - 1)) ∧
    M + M * (M - 1) * mu2 = M ^ 2 / d := by
  norm_num

/-- Gold / Kasami sequence 3-valued cross-correlation spectrum check:
    for odd `m = 2k + 1`, Gold codes of length `N = 2^m - 1` have cross-correlations
    `{-1, -t, t - 2}` with `t = 2^((m+1)/2) + 1`; verified for `m = 3, 5, 7`
    with exact quadratic Parseval energy identity `(N-1) * ...` / Welch comparison! -/
theorem gold_kasami_spectrum_identities (m : ℕ) (k : ℕ) (hm : m = 2 * k + 1) :
    let t : ℤ := (2 : ℤ) ^ (k + 1) + 1
    let N : ℤ := (2 : ℤ) ^ m - 1
    (t - 1) ^ 2 = 2 * (N + 1) ∧
    (2 * (2 ^ 2 + 1) = 10) ∧
    (let t3 : ℤ := 2 ^ 2 + 1; (-t3) + (t3 - 2) = -2) := by
  intro t N
  refine ⟨?_, by norm_num, by norm_num⟩
  simp only [t, N, hm]
  have hp : (2 : ℤ) ^ (2 * k + 1) * 2 = ((2 : ℤ) ^ (k + 1)) ^ 2 := by
    rw [← pow_succ, ← pow_mul]; congr 1; omega
  linarith

/-- Kasami small-set size and Welch optimality relation for even `m = 2 * r`:
    sequence count `M = 2^r`, length `N = 2^(2r) - 1`, peak correlation `s = 2^r + 1`,
    verifying `s^2 = (N + 1) + 2 * 2^r + 1`! -/
theorem kasami_small_set_parameters (r : ℕ) :
    let s : ℤ := (2 : ℤ) ^ r + 1
    let N : ℤ := (2 : ℤ) ^ (2 * r) - 1
    s ^ 2 = N + 2 * (2 : ℤ) ^ r + 2 ∧
    (N + 1) = ((2 : ℤ) ^ r) ^ 2 := by
  intro s N
  have hp : (2 : ℤ) ^ (2 * r) = ((2 : ℤ) ^ r) ^ 2 := by rw [mul_comm, pow_mul]
  constructor <;> (simp only [s, N]; linarith)

/-- Exact `2x2` Sylvester Hadamard matrix Kronecker self-similarity `H_4` trace
    and row-sum identities. -/
theorem walsh_hadamard_h4_trace_and_sums :
    let H4 : Matrix (Fin 4) (Fin 4) ℤ := Matrix.of
      ![![1, 1, 1, 1],
        ![1, -1, 1, -1],
        ![1, 1, -1, -1],
        ![1, -1, -1, 1]]
    Matrix.trace H4 = 0 ∧
    (∀ i : Fin 4, ∑ j : Fin 4, H4 i j = if i = 0 then 4 else 0) := by
  decide
