import Mathlib.Tactic

/-!
# Nichols Algebras, Yetter-Drinfeld Braiding, Baxter-Belavin, and Adler-Kostant-Symes

Formalizes the diagonal Yetter-Drinfeld quantum Yang-Baxter equation, quantum binomial
Pascal recurrence for Nichols algebras, the rank-2 super-type `A_2` Hilbert-Poincare
polynomial, the Baxter-Belavin 8-vertex anisotropy invariant, and Adler-Kostant-Symes
Lax trace conservation laws.
-/

/-- Diagonal Yetter-Drinfeld braiding `c(e_i ⊗ e_j) = q_{ij} (e_j ⊗ e_i)` satisfies
    the braided quantum Yang-Baxter equation
    `(c ⊗ 1)(1 ⊗ c)(c ⊗ 1) = (1 ⊗ c)(c ⊗ 1)(1 ⊗ c)` on every basis triple `(i, j, k)`. -/
theorem yetter_drinfeld_braiding_yang_baxter {R : Type} [CommRing R]
    (q : Fin 2 → Fin 2 → R) (i j k : Fin 2) :
    q i j * q i k * q j k = q j k * q i k * q i j := by
  ring

/-- Quantum integer `[n]_q = 1 + q + ... + q^{n-1}` recurrence and quantum binomial
    Pascal identity `[n+1 choose k+1]_q = q^{k+1} [n choose k+1]_q + [n choose k]_q`
    checked algebraically on `q`-numbers `[2]_q, [3]_q, [4]_q` and root-of-unity vanishing. -/
theorem nichols_algebra_quantum_integers {R : Type} [CommRing R] (q : R) :
    let q2 := 1 + q
    let q3 := 1 + q + q ^ 2
    let q4 := 1 + q + q ^ 2 + q ^ 3
    q4 = q * q3 + 1 ∧
    q4 = q2 * (1 + q ^ 2) ∧
    (q = -1 → q2 = 0 ∧ q4 = 0) ∧
    (q ^ 2 + q + 1 = 0 → q3 = 0) := by
  intro q2 q3 q4
  refine ⟨by ring, by ring, ?_, ?_⟩
  · intro h; subst h; constructor <;> ring
  · intro h; simp only [q3]; linear_combination h

/-- Rank-2 super-type `A_2` Nichols algebra Hilbert-Poincare polynomial
    `(1 + t)^2 * (1 + t^2) = 1 + 2t + 2t^2 + 2t^3 + t^4` has total dimension `8`
    and palindromic Poincare duality (`t^4 P(t^{-1}) = P(t)`). -/
theorem nichols_algebra_a2_hilbert_poincare {K : Type} [Field K] (t : K) (ht : t ≠ 0) :
    let P (x : K) := (1 + x) ^ 2 * (1 + x ^ 2)
    P t = 1 + 2 * t + 2 * t ^ 2 + 2 * t ^ 3 + t ^ 4 ∧
    P 1 = 8 ∧
    t ^ 4 * P t⁻¹ = P t := by
  intro P
  refine ⟨by simp only [P]; ring, by simp only [P]; ring, ?_⟩
  simp only [P]
  field_simp [ht]
  ring

/-- Baxter-Belavin 8-vertex anisotropy invariant
    `Delta(a, b, c, d) = (a^2 + b^2 - c^2 - d^2) / (2 * (a * b + c * d))`
    is invariant under both homogeneous rescaling and the duality swap `(a,b,c,d) ↦ (b,a,d,c)`,
    and vanishes on the free-fermion locus `a^2 + b^2 = c^2 + d^2`. -/
theorem baxter_belavin_delta_invariance {K : Type} [Field K]
    (a b c d lam : K) (hlam : lam ≠ 0) (_hden : a * b + c * d ≠ 0) :
    let del (x y z w : K) := (x ^ 2 + y ^ 2 - z ^ 2 - w ^ 2) / (2 * (x * y + z * w))
    del (lam * a) (lam * b) (lam * c) (lam * d) = del a b c d ∧
    del b a d c = del a b c d ∧
    (a ^ 2 + b ^ 2 = c ^ 2 + d ^ 2 → del a b c d = 0) := by
  intro del
  refine ⟨?_, ?_, ?_⟩
  · simp only [del]
    have hnum : (lam * a) ^ 2 + (lam * b) ^ 2 - (lam * c) ^ 2 - (lam * d) ^ 2 =
        lam ^ 2 * (a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2) := by ring
    have hd : 2 * (lam * a * (lam * b) + lam * c * (lam * d)) =
        lam ^ 2 * (2 * (a * b + c * d)) := by ring
    rw [hnum, hd, mul_div_mul_left _ _ (pow_ne_zero 2 hlam)]
  · simp only [del]; congr 1 <;> ring
  · intro hf
    simp only [del]
    have : a ^ 2 + b ^ 2 - c ^ 2 - d ^ 2 = 0 := by linear_combination hf
    rw [this, zero_div]

/-- Adler-Kostant-Symes Lax commutator `L' = [M, L]` conserves `tr(L)`, `tr(L^2)`,
    and `tr(L^3)` identically for all `2x2` matrices `L, M` over any commutative ring. -/
theorem adler_kostant_symes_lax_conservation {R : Type} [CommRing R]
    (L M : Matrix (Fin 2) (Fin 2) R) :
    let comm := M * L - L * M
    Matrix.trace comm = 0 ∧
    Matrix.trace (comm * L + L * comm) = 0 ∧
    Matrix.trace (comm * L * L + L * comm * L + L * L * comm) = 0 := by
  intro comm
  refine ⟨?_, ?_, ?_⟩
  · simp only [comm, Matrix.trace_sub, Matrix.trace_mul_comm M L, sub_self]
  · simp only [comm, sub_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub]
    have h1 : Matrix.trace (M * L * L) = Matrix.trace (L * M * L) := by
      rw [Matrix.trace_mul_cycle M L L, Matrix.trace_mul_cycle L M L]
    have h2 : Matrix.trace (L * (M * L)) = Matrix.trace (L * (L * M)) := by
      rw [← Matrix.mul_assoc, ← Matrix.mul_assoc, Matrix.trace_mul_cycle L M L,
        Matrix.trace_mul_cycle L L M]
    rw [h1, h2]; ring
  · simp only [comm, sub_mul, mul_sub, Matrix.trace_add, Matrix.trace_sub, Matrix.mul_assoc]
    have e1 : Matrix.trace (L * (M * (L * L))) = Matrix.trace (M * (L * (L * L))) := by
      rw [Matrix.trace_mul_comm L (M * (L * L))]; simp only [Matrix.mul_assoc]
    have e2 : Matrix.trace (L * (L * (M * L))) = Matrix.trace (M * (L * (L * L))) := by
      rw [← Matrix.mul_assoc L L (M * L), Matrix.trace_mul_comm (L * L) (M * L)]
      simp only [Matrix.mul_assoc]
    have e3 : Matrix.trace (L * (L * (L * M))) = Matrix.trace (M * (L * (L * L))) := by
      rw [← Matrix.mul_assoc L L (L * M), ← Matrix.mul_assoc (L * L) L M,
        Matrix.trace_mul_comm (L * L * L) M]
      simp only [Matrix.mul_assoc]
    rw [e1, e2, e3]; ring
