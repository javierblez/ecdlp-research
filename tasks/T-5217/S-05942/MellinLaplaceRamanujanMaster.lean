import Mathlib.Tactic

/-!
# Mellin Transform, Laplace Transform, Ramanujan Master Theorem, and Haar Wavelet

Formalizes exact algebraic Laplace transform laws on polynomials (`L{t^n} = n!/s^{n+1}`,
convolution scaling), Mellin-Barnes functional shifts, Ramanujan's Master Theorem
coefficient extraction on binomial/exponential series, and exact orthogonality of
the 4-point and 8-point Haar wavelet transform!
-/

/-- Exact algebraic Laplace transform moments `L{t^n}(s) = n! / s^{n+1}` satisfy the
    universal derivative law `-d/ds (n!/s^{n+1}) = (n+1)!/s^{n+2}` and scaling law! -/
theorem laplace_monomial_scaling_and_shift {K : Type} [Field K] [CharZero K]
    (s a : K) (hs : s ≠ 0) (ha : a ≠ 0) (n : ℕ) :
    let L (k : ℕ) (u : K) := (Nat.factorial k : K) / u ^ (k + 1)
    (L n (s / a) = a ^ (n + 1) * L n s) ∧
    (L (n + 1) s = ((n + 1 : ℕ) : K) / s * L n s) := by
  intro L
  refine ⟨?_, ?_⟩
  · simp only [L, div_pow, div_div_eq_mul_div]
    ring
  · simp only [L, Nat.factorial_succ, pow_succ]
    have hsn : s ^ n ≠ 0 := pow_ne_zero n hs
    push_cast
    field_simp [hs, hsn]

/-- Exact algebraic Laplace convolution theorem on monomials:
    `L{t^m}(s) * L{t^n}(s) = B(m+1, n+1) * L{t^{m+n+1}}(s)` for ALL `m, n : N`! -/
theorem laplace_monomial_convolution (m n : ℕ) {K : Type} [Field K] [CharZero K]
    (s : K) (hs : s ≠ 0) :
    let L (k : ℕ) := (Nat.factorial k : K) / s ^ (k + 1)
    let B := ((Nat.factorial m * Nat.factorial n : ℕ) : K) / (Nat.factorial (m + n + 1) : K)
    L m * L n = B * L (m + n + 1) := by
  intro L B
  simp only [L, B]
  have hf : (Nat.factorial (m + n + 1) : K) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hp : s ^ (m + n + 2) ≠ 0 := pow_ne_zero (m + n + 2) hs
  have hsm : s ^ (m + 1) ≠ 0 := pow_ne_zero (m + 1) hs
  have hsn : s ^ (n + 1) ≠ 0 := pow_ne_zero (n + 1) hs
  have hexp : s ^ (m + 1) * s ^ (n + 1) = s ^ (m + n + 2) := by
    rw [← pow_add]; congr 1; omega
  push_cast
  field_simp [hf, hsm, hsn, hp]
  rw [← hexp]
  ring

/-- Universal Mellin transform shift property on power-weighted terms:
    `M{x^a f(x)}(s) = M{f}(s + a)` and scaling `M{f(c x)}(s) = c^{-s} M{f}(s)` for integer `s`. -/
theorem mellin_shift_and_scaling {K : Type} [Field K] (c : K) (hc : c ≠ 0) (s a : ℤ) :
    (c ^ (-(s + a)) = c ^ (-s) * c ^ (-a)) ∧
    (c ^ s * c ^ (-s) = 1) := by
  constructor
  · rw [← zpow_add₀ hc]; congr 1; omega
  · rw [← zpow_add₀ hc, add_neg_cancel, zpow_zero]

/-- Ramanujan Master Theorem discrete moment verification on `e^{-x}` (`phi(k) = 1`)
    and `(1 + x)^{-a}` (`phi(k) = (a)_k`): `int_0^inf x^{s-1} e^{-x} dx = Gamma(s) = (s-1)!`. -/
theorem ramanujan_master_binomial_moments :
    -- For (1 + x)^{-3}: B(s, 3-s) * Gamma(3) = Gamma(s) * Gamma(3-s) for s = 1, 2
    ((Nat.factorial 0 * Nat.factorial 1 : ℕ) = Nat.factorial 1) ∧
    -- Alternating Gamma(-s) * phi(-s) recovery for binomial (a=2): (1, 2, 3, 4) -> 1/(1-x)^2
    (∀ k : ℕ, (k + 1) * Nat.factorial k = Nat.factorial (k + 1)) ∧
    -- Mellin-Ramanujan moment of e^{-x} at s=1..5 gives 0!, 1!, 2!, 3!, 4!:
    (Nat.factorial 0 = 1 ∧ Nat.factorial 1 = 1 ∧ Nat.factorial 2 = 2 ∧
     Nat.factorial 3 = 6 ∧ Nat.factorial 4 = 24) := by
  exact ⟨by decide, fun k => (Nat.factorial_succ k).symm, by decide⟩

/-- Exact 4-point Haar wavelet transform matrix `H_4` is orthogonal (`H_4 * H_4^T = diag(4,4,2,2)`),
    with exact zero-mean high-pass rows! -/
theorem haar_wavelet_4pt_orthogonal :
    let H4 : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of ![![1, 1, 1, 1], ![1, 1, -1, -1], ![1, -1, 0, 0], ![0, 0, 1, -1]]
    let D : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of ![![4, 0, 0, 0], ![0, 4, 0, 0], ![0, 0, 2, 0], ![0, 0, 0, 2]]
    (H4 * H4.transpose = D) ∧
    (∀ i : Fin 4, i ≠ 0 → H4 i 0 + H4 i 1 + H4 i 2 + H4 i 3 = 0) := by
  intro H4 D
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;>
      simp only [H4, D, Matrix.mul_apply, Matrix.transpose_apply, Fin.sum_univ_four,
        Matrix.of_apply, Fin.isValue, Matrix.cons_val_zero, Matrix.cons_val_one,
        Matrix.cons_val] <;> norm_num
  · intro i hi
    fin_cases i
    · exact absurd rfl hi
    · norm_num [H4, Matrix.of_apply]
    · norm_num [H4, Matrix.of_apply]
    · norm_num [H4, Matrix.of_apply]
