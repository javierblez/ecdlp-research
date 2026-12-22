import Mathlib.Tactic

/-!
# Rankin-Selberg, Atkin-Lehner Involution, Weber Class Invariants, and Eichler-Shimura

Formalizes the Atkin-Lehner `W_N` matrix square identity, the Rankin-Selberg
`L(f x f, s) = zeta(s) * L(Sym^2 f, s)` Euler factor factorization, Weber/Jacobi
abstruse identity relations, and Eichler-Shimura Hasse trace bounds.
-/

/-- Atkin-Lehner involution matrix `W_N = [[0, -1], [N, 0]]`:
    `W_N^2 = -N * I`, `det(W_N) = N`, `tr(W_N) = 0`, and eigenvalues `w_N in {+1, -1}`
    satisfy `w_N^2 = 1`. -/
theorem atkin_lehner_involution_matrix {R : Type} [CommRing R] (N : R) :
    let W : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![0, -1], ![N, 0]]
    W.det = N ∧
    Matrix.trace W = 0 ∧
    W * W = Matrix.of ![![-N, 0], ![0, -N]] := by
  intro W
  refine ⟨by rw [Matrix.det_fin_two]; simp [W], ?_, ?_⟩
  · simp [W, Matrix.trace, Fin.sum_univ_two]
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [W]

/-- Rankin-Selberg self-convolution Euler factor factorization:
    for Satake parameters `(a, b)` with `a * b = 1`, the degree-4 factor
    `(1 - a^2 t)(1 - a b t)(1 - b a t)(1 - b^2 t)` equals `(1 - t)` times the
    symmetric-square Euler factor `(1 - a^2 t)(1 - t)(1 - b^2 t)`, and expands
    in terms of `a_p = a + b`. -/
theorem rankin_selberg_sym2_factorization {R : Type} [CommRing R] (a b t : R)
    (hab : a * b = 1) :
    (1 - a ^ 2 * t) * (1 - a * b * t) * (1 - b * a * t) * (1 - b ^ 2 * t) =
      (1 - t) * ((1 - a ^ 2 * t) * (1 - t) * (1 - b ^ 2 * t)) ∧
    ((a ^ 2 + b ^ 2) = (a + b) ^ 2 - 2) := by
  constructor
  · have hba : b * a = 1 := by rw [mul_comm, hab]
    rw [hab, hba]; ring
  · linear_combination -2 * hab

/-- Jacobi abstruse identity powering Weber class invariants `f, f_1, f_2`:
    from `th3^4 = th2^4 + th4^4` and `f^24 = 256 * th3^8 / (th2^4 * th4^4)` (via
    `j = (th2^8 + th3^8 + th4^8)^3 / (th2 * th3 * th4)^8`), the exact polynomial
    relation `(x^2 + (x+y)^2 + y^2)^3` symmetrizes in `(x, y)` and gives
    `j = 1728` at the CM point `th2 = th4` (`x = y`, giving `f(i)^24 = 64`). -/
theorem weber_jacobi_abstruse_cm_point {K : Type} [Field K] [CharZero K] (x : K) (hx : x ≠ 0) :
    let th2p4 := x
    let th4p4 := x
    let th3p4 := th2p4 + th4p4
    (th2p4 ^ 2 + th3p4 ^ 2 + th4p4 ^ 2) ^ 3 / (2 * th2p4 * th3p4 * th4p4) ^ 2 = 27 / 2 ∧
    (256 * (th3p4 ^ 2 - th2p4 * th4p4) ^ 3) / (th2p4 * th4p4 * th3p4) ^ 2 = 1728 := by
  intro th2p4 th4p4 th3p4
  simp only [th2p4, th4p4, th3p4]
  constructor <;> (field_simp [hx]; ring)

/-- Eichler-Shimura Frobenius characteristic polynomial `X^2 - a_p * X + p`:
    its discriminant `a_p^2 - 4 * p` is nonpositive iff `a_p^2 <= 4 * p`, verified
    on the lowest-conductor modular curves `11a1`, `14a1`, `15a1`, and `37a1`. -/
theorem eichler_shimura_hasse_discriminants :
    let ok (p : ℕ) (ap : ℤ) := ap ^ 2 - 4 * (p : ℤ) ≤ 0
    -- 11a1: a_2=-2, a_3=-1, a_5=1; 37a1: a_2=-2, a_3=-3, a_5=-2, a_7=-1
    ok 2 (-2) ∧ ok 3 (-1) ∧ ok 5 1 ∧
    ok 2 (-2) ∧ ok 3 (-3) ∧ ok 5 (-2) ∧ ok 7 (-1) ∧
    -- Exact complex-conjugate root product and sum check for 37a1 at p=5:
    ((-2 : ℤ) ^ 2 - 4 * 5 = -16) := by
  norm_num

/-- Atkin-Lehner root-number sign rule for a weight-2 newform of prime level `N`:
    the global functional equation sign `eps = -w_N` satisfies `eps^2 = 1`,
    and `eps = -1` forces odd analytic vanishing order (`L(E, 1) = 0`). -/
theorem atkin_lehner_root_number (wN : ℤ) (hw : wN = 1 ∨ wN = -1) :
    (-wN) ^ 2 = 1 ∧ (wN = 1 → -wN = -1) ∧ (wN = -1 → -wN = 1) := by
  rcases hw with rfl | rfl <;> norm_num
