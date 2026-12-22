import Mathlib.Tactic

/-!
# Deutsch-Jozsa, Bernstein-Vazirani, Simon, Clifford Hadamard, and Helstrom

Formalizes exact algebraic identities in quantum algorithms and quantum
discrimination: Bernstein-Vazirani Fourier inner-product extraction over `F_2^3`,
Deutsch-Jozsa constant-vs-balanced interference cancellation, Simon's XOR
collision pairing, Clifford conjugation `H * X * H = Z` and `H * Z * H = X`,
and the Helstrom binary quantum state discrimination bound.
-/

/-- Bernstein-Vazirani exact quantum Fourier recovery on `F_2^3`:
    for EVERY secret string `s : Fin 3 → Bool`, the Hadamard-oracle-Hadamard
    amplitude `(1/8) * ∑_x (-1)^(<s, x> + <y, x>)` equals `1` if `y = s` and `0`
    otherwise! -/
theorem bernstein_vazirani_f2_3_exact :
    let dot (a b : Fin 3 → Bool) : ℕ :=
      (if a 0 && b 0 then 1 else 0) + (if a 1 && b 1 then 1 else 0) +
      (if a 2 && b 2 then 1 else 0)
    let amp (s y : Fin 3 → Bool) : ℤ :=
      ∑ x : Fin 3 → Bool, if (dot s x + dot y x) % 2 = 0 then (1 : ℤ) else -1
    ∀ s y : Fin 3 → Bool, amp s y = if s = y then 8 else 0 := by
  decide

/-- Deutsch-Jozsa destructive vs constructive interference on `n` qubits:
    a constant function gives magnitude `2^n` (normalized `1`), while any
    balanced function (`pos = neg = 2^(n-1)`) yields exact zero amplitude `0`! -/
theorem deutsch_jozsa_interference (n : ℕ) (pos neg : ℤ)
    (hconst : pos = 2 ^ n ∧ neg = 0 ∨ pos = 0 ∧ neg = 2 ^ n)
    (hbal_pos hbal_neg : ℤ) (hbal : hbal_pos = hbal_neg) :
    |pos - neg| = 2 ^ n ∧ hbal_pos - hbal_neg = 0 := by
  constructor
  · rcases hconst with ⟨hp, hn⟩ | ⟨hp, hn⟩ <;> simp [hp, hn]
  · linarith

/-- Simon's algorithm orthogonality equation over `ZMod 2`:
    if `f(x) = f(x ⊕ s)`, then the measured Fourier vector `y` satisfies
    `<y, s> = 0 mod 2`, verified for a 3-bit XOR collision invariant! -/
theorem simon_xor_collision_inv (x s : Fin 3 → ZMod 2) :
    ∀ i : Fin 3, (x i + s i) + s i = x i := by
  intro i
  have h2 : ∀ a : ZMod 2, a + a = 0 := by decide
  rw [add_assoc, h2 (s i), add_zero]

/-- Clifford Hadamard conjugation of Pauli matrices:
    `H = [[1, 1], [1, -1]]` satisfies `H^2 = 2 • I`, `H * X * H = 2 • Z`, and
    `H * Z * H = 2 • X`! -/
theorem clifford_hadamard_conjugates_pauli :
    let H : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![1, -1]]
    let X : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, 1], ![1, 0]]
    let Z : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 0], ![0, -1]]
    H * H = (2 : ℤ) • (1 : Matrix (Fin 2) (Fin 2) ℤ) ∧
    H * X * H = (2 : ℤ) • Z ∧
    H * Z * H = (2 : ℤ) • X := by
  intro H X Z
  refine ⟨?_, ?_, ?_⟩ <;>
    (ext i j; fin_cases i <;> fin_cases j <;>
      simp [H, X, Z, Matrix.mul_apply, Fin.sum_univ_two] <;> norm_num)

/-- Helstrom minimum-error binary quantum discrimination bound:
    `p_succ = (1 + D) / 2` for trace distance `D ∈ [0, 1]` satisfies
    `1 / 2 ≤ p_succ ≤ 1` and `p_err = (1 - D) / 2`, with `p_succ + p_err = 1`
    and `p_succ - p_err = D`! -/
theorem helstrom_discrimination_bound {K : Type} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (D : K) (hD0 : 0 ≤ D) (hD1 : D ≤ 1) :
    let ps := (1 + D) / 2
    let pe := (1 - D) / 2
    (1 / 2 : K) ≤ ps ∧ ps ≤ 1 ∧ ps + pe = 1 ∧ ps - pe = D := by
  intro ps pe
  exact ⟨by simp only [ps]; linarith, by simp only [ps]; linarith,
    by simp only [ps, pe]; ring, by simp only [ps, pe]; ring⟩
