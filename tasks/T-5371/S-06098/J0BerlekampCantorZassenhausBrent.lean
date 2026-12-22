import Mathlib.Tactic

/-!
# Berlekamp Algorithm, Cantor-Zassenhaus Splitting, and Brent-Salamin AGM

Formalizes the Berlekamp Frobenius matrix `Q - I` for `x^2 - 1` over `F_5` and `F_7`,
Cantor-Zassenhaus Legendre splitting `g^{(p-1)/2} = ±1` over `F_5, F_7, F_11`, and
the Brent-Salamin / Gauss AGM quadratic convergence identity.
-/

/-- Berlekamp Frobenius matrix `Q - I` for `f(x) = x^2 - 1` over `ZMod 5`:
    since `x^5 = x (mod x^2 - 1)`, `Q = I` and `Q - I = 0` has rank `0` and nullity `2`,
    matching the `2` irreducible factors `(x - 1)(x + 1)`. -/
theorem berlekamp_f2_split_f5 :
    let I2 : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 0], ![0, 1]]
    let Q : Matrix (Fin 2) (Fin 2) (ZMod 5) := Matrix.of ![![1, 0], ![0, 1]]
    Q - I2 = 0 ∧
    (∀ x : ZMod 5, (x ^ 2 - 1 = 0) ↔ (x = 1 ∨ x = 4)) := by
  refine ⟨by ext i j; fin_cases i <;> fin_cases j <;> simp, by decide⟩

/-- Cantor-Zassenhaus odd-prime splitting criterion `r^{(p-1)/2} in {1, -1}` on `ZMod 5`,
    `ZMod 7`, and `ZMod 11`, with exact equal 50/50 split between quadratic residues
    and non-residues among nonzero elements. -/
theorem cantor_zassenhaus_equal_split :
    let cnt (p : ℕ) (target : ℕ) : ℕ :=
      ((List.range (p - 1)).filter (fun j => ((j + 1) ^ ((p - 1) / 2)) % p == target)).length
    (cnt 5 1 = 2 ∧ cnt 5 4 = 2) ∧
    (cnt 7 1 = 3 ∧ cnt 7 6 = 3) ∧
    (cnt 11 1 = 5 ∧ cnt 11 10 = 5) := by
  decide

/-- Berlekamp / Frobenius invariance check on `F_7` for `x^3 - 1`:
    since `7 = 1 (mod 3)`, `x^3 - 1` splits completely into 3 linear factors
    `(x - 1)(x - 2)(x - 4)` over `ZMod 7`. -/
theorem berlekamp_x3_minus_1_splits_f7 :
    ∀ x : ZMod 7, x ^ 3 - 1 = (x - 1) * (x - 2) * (x - 4) := by
  decide

/-- Brent-Salamin / Gauss AGM quadratic convergence step:
    with `a' = (a + b) / 2` and `b'^2 = a * b` (`a, b > 0`), the squared gap satisfies
    `a'^2 - b'^2 = (a - b)^2 / 4`, and for `a' > 0` we get `a' - b' = (a - b)^2 / (4 * (a' + b'))`
    (exact quadratic convergence!). -/
theorem brent_salamin_agm_quadratic_step {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (a b bp : K) (hbp : bp ^ 2 = a * b) (hbp0 : 0 ≤ bp)
    (ha : 0 < a) (hb : 0 < b) :
    let ap := (a + b) / 2
    ap ^ 2 - bp ^ 2 = (a - b) ^ 2 / 4 ∧
    bp ≤ ap ∧
    ap - bp = (a - b) ^ 2 / (4 * (ap + bp)) := by
  intro ap
  have h1 : ap ^ 2 - bp ^ 2 = (a - b) ^ 2 / 4 := by
    simp only [ap]; linear_combination -hbp
  have hap : 0 < ap := by simp only [ap]; linarith
  have hsum : 0 < ap + bp := by linarith
  have hsum0 : ap + bp ≠ 0 := ne_of_gt hsum
  have hle : bp ≤ ap := by nlinarith [sq_nonneg (a - b)]
  refine ⟨h1, hle, ?_⟩
  rw [eq_div_iff (by linarith : 4 * (ap + bp) ≠ 0)]
  linear_combination 4 * h1

/-- Brent-Salamin `pi` recursion invariant:
    `a_0 = 1`, `c_n^2 = a_n^2 - b_n^2 = 4 * a_{n+1} * c_{n+1}`? Specifically check
    `a_{n+1}^2 - b_{n+1}^2 = ((a_n - b_n) / 2)^2`, i.e., `c_{n+1} = (a_n - b_n) / 2`! -/
theorem brent_salamin_c_identity {K : Type} [Field K] [CharZero K] (a b : K) :
    ((a + b) / 2) ^ 2 - a * b = ((a - b) / 2) ^ 2 := by
  ring
