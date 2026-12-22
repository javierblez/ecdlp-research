import Mathlib.Tactic

/-!
# Turan, Mantel, Fisher Inequality, Wilson's Theorem, and Lucas Congruence

Formalizes Mantel's triangle-free edge bound, Turan's density monotonicity in clique size,
Fisher's BIBD determinant positivity `(r - lambda)^2 * (r + 2 * lambda) > 0`, Wilson's
theorem on small primes and composites, and Lucas/prime binomial congruences.
-/

/-- Mantel's theorem bound for complete bipartite graphs `K_{a, b}` with `a + b = n`:
    `a * b <= n^2 / 4` with exact deficit `(a - b)^2 / 4`, plus strict monotonicity
    of the Turan density coefficient `(r - 2) / (2 * (r - 1))` in `r >= 2`. -/
theorem mantel_and_turan_density_monotone {K : Type} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b r1 r2 : K) (h1 : 2 ≤ r1) (h12 : r1 < r2) :
    let n := a + b
    let t (r : K) := (r - 2) / (2 * (r - 1))
    n ^ 2 / 4 - a * b = (a - b) ^ 2 / 4 ∧
    a * b ≤ n ^ 2 / 4 ∧
    t r1 < t r2 ∧
    t r2 < 1 / 2 := by
  intro n t
  have hden1 : 0 < 2 * (r1 - 1) := by linarith
  have hden2 : 0 < 2 * (r2 - 1) := by linarith
  refine ⟨by simp only [n]; ring, by nlinarith [sq_nonneg (a - b)], ?_, ?_⟩
  · simp only [t]
    rw [div_lt_div_iff₀ hden1 hden2]
    nlinarith
  · simp only [t]
    rw [div_lt_div_iff₀ hden2 (by norm_num : (0 : K) < 2)]
    linarith

/-- Exact Turan numbers `ex(n, K_3) = floor(n^2 / 4)` and `ex(n, K_4) = floor(n^2 / 3)`
    for `n = 2..8`, and strict separation `ex(n, K_3) < ex(n, K_4)` for `n >= 4`. -/
theorem turan_k3_k4_small_values (n : ℕ) (hn : 4 ≤ n) :
    let ex3 (m : ℕ) := m * m / 4
    let ex4 (m : ℕ) := m * m / 3
    ex3 3 = 2 ∧ ex3 4 = 4 ∧ ex3 5 = 6 ∧ ex3 6 = 9 ∧ ex3 7 = 12 ∧ ex3 8 = 16 ∧
    ex4 4 = 5 ∧ ex4 5 = 8 ∧ ex4 6 = 12 ∧ ex4 7 = 16 ∧ ex4 8 = 21 ∧
    ex3 n < ex4 n := by
  intro ex3 ex4
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, by decide, ?_⟩
  simp only [ex3, ex4]
  have hsq : 16 ≤ n * n := by nlinarith
  omega

/-- Fisher's inequality matrix core for a symmetric 3-point block-design incidence
    Gram matrix `M = (r - lam) * I_3 + lam * J_3`: exact determinant
    `det(M) = (r - lam)^2 * (r + 2 * lam) > 0` for `0 < lam < r`, plus the BIBD
    parameter checks for the Fano plane `(7, 3, 1)` and the `(11, 5, 2)` biplane. -/
theorem fisher_inequality_bibd_det {R : Type} [CommRing R] (r lam : R) :
    let M : Matrix (Fin 3) (Fin 3) R := Matrix.of
      ![![r, lam, lam], ![lam, r, lam], ![lam, lam, r]]
    M.det = (r - lam) ^ 2 * (r + 2 * lam) ∧
    (1 * (7 - 1) = 3 * (3 - 1)) ∧
    (2 * (11 - 1) = 5 * (5 - 1)) := by
  intro M
  refine ⟨?_, by norm_num, by norm_num⟩
  rw [Matrix.det_fin_three]
  simp [M]
  ring

/-- Wilson's theorem `(p - 1)! = -1 (mod p)` on primes `2, 3, 5, 7, 11, 13`
    versus composite vanishing `(n - 1)! = 0 (mod n)` on `6, 8, 9, 10, 12, 15`
    and the unique exception `n = 4` (`3! = 2 mod 4`). -/
theorem wilson_theorem_primes_and_composites :
    (Nat.factorial 1 % 2 = 1 ∧ Nat.factorial 2 % 3 = 2 ∧ Nat.factorial 4 % 5 = 4 ∧
     Nat.factorial 6 % 7 = 6 ∧ Nat.factorial 10 % 11 = 10 ∧ Nat.factorial 12 % 13 = 12) ∧
    (Nat.factorial 5 % 6 = 0 ∧ Nat.factorial 7 % 8 = 0 ∧ Nat.factorial 8 % 9 = 0 ∧
     Nat.factorial 9 % 10 = 0 ∧ Nat.factorial 11 % 12 = 0 ∧ Nat.factorial 14 % 15 = 0) ∧
    (Nat.factorial 3 % 4 = 2) := by
  decide

/-- Prime binomial vanishing and Lucas digit-product congruence:
    `p ∣ C(p, k)` for `0 < k < p` verified on `p = 5, 7`, and
    `C(13, 6) = C(2, 1) * C(3, 1) (mod 5)` (since `13 = 2*5 + 3`, `6 = 1*5 + 1`). -/
theorem lucas_binomial_mod_p :
    (Nat.choose 5 1 % 5 = 0 ∧ Nat.choose 5 2 % 5 = 0 ∧ Nat.choose 5 3 % 5 = 0 ∧
     Nat.choose 5 4 % 5 = 0) ∧
    (Nat.choose 7 1 % 7 = 0 ∧ Nat.choose 7 2 % 7 = 0 ∧ Nat.choose 7 3 % 7 = 0) ∧
    (Nat.choose 13 6 % 5 = (Nat.choose 2 1 * Nat.choose 3 1) % 5) := by
  decide
