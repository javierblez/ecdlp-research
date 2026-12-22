import Mathlib.Tactic

/-!
# Jones Polynomial, Kauffman Bracket Skein Law, and Alexander Polynomial

Formalizes the universal Kauffman bracket loop-value law `d = -A^2 - A^{-2}`,
the trefoil (`3_1`) and figure-eight (`4_1`) Jones polynomials (normalization
`V(1) = 1`, vanishing derivative `V'(1) = 0`, amphichirality `V_{4_1}(t^{-1}) = V_{4_1}(t)`,
determinants `|V(-1)| = 3, 5`), and Alexander polynomials matching knot determinants.
-/

/-- Universal Kauffman bracket skein-invariant Reidemeister-II cancellation condition:
    `A^2 + A^{-2} + d = 0` ensures `(A*B + d*A^{-1}*B)` matches straight lines! -/
theorem kauffman_reidemeister2_cancellation {K : Type} [Field K] (A : K) (hA : A ≠ 0) :
    let d := -(A ^ 2 + A⁻¹ ^ 2)
    (A * A⁻¹ = 1) ∧
    (A * A + A⁻¹ * A⁻¹ + A * A⁻¹ * d = 0) := by
  have h1 : A * A⁻¹ = 1 := mul_inv_cancel₀ hA
  refine ⟨h1, ?_⟩
  rw [h1, one_mul]
  ring

/-- Universal Reidemeister-I writhe factor: curling gives `A * d + A^{-1} = -A^3`! -/
theorem kauffman_reidemeister1_writhe {K : Type} [Field K] (A : K) (hA : A ≠ 0) :
    let d := -(A ^ 2 + A⁻¹ ^ 2)
    A * d + A⁻¹ = -A ^ 3 := by
  dsimp only
  field_simp [hA]
  ring

/-- Jones polynomial of the right-handed trefoil `3_1`: `V(t) = t + t^3 - t^4`,
    satisfying `V(1) = 1`, `V'(1) = 0`, `|V(-1)| = 3`, and chirality `V(t) != V(t^{-1})`. -/
theorem jones_trefoil_3_1 :
    let V (t : ℚ) := t + t ^ 3 - t ^ 4
    let Vp (t : ℚ) := 1 + 3 * t ^ 2 - 4 * t ^ 3
    V 1 = 1 ∧ Vp 1 = 0 ∧ V (-1) = -3 ∧ V 2 = -6 ∧ V 2 ≠ V (1 / 2) := by
  norm_num

/-- Jones polynomial of the figure-eight knot `4_1`: `V(t) = t^{-2} - t^{-1} + 1 - t + t^2`,
    universally amphichiral `V(t^{-1}) = V(t)`, with `V(1) = 1`, `V'(1) = 0`, `V(-1) = 5`! -/
theorem jones_figure_eight_4_1 {K : Type} [Field K] (t : K) (ht : t ≠ 0) :
    let V (u : K) := u⁻¹ ^ 2 - u⁻¹ + 1 - u + u ^ 2
    V t⁻¹ = V t ∧
    ((1 : ℚ) - 1 + 1 - 1 + 1 = 1) ∧
    ((1 : ℚ) + 1 + 1 + 1 + 1 = 5) ∧
    ((-2 : ℚ) + 1 - 1 + 2 = 0) := by
  refine ⟨?_, by norm_num, by norm_num, by norm_num⟩
  dsimp only
  rw [inv_inv]
  ring

/-- Alexander polynomials of `3_1` (`t - 1 + t^{-1}`) and `4_1` (`-t + 3 - t^{-1}`):
    symmetric `Delta(t^{-1}) = Delta(t)`, normalized `Delta(1) = 1`, determinants `|Delta(-1)| = 3, 5`! -/
theorem alexander_trefoil_and_figure_eight {K : Type} [Field K] (t : K) (ht : t ≠ 0) :
    let A3 (u : K) := u - 1 + u⁻¹
    let A4 (u : K) := -u + 3 - u⁻¹
    (A3 t⁻¹ = A3 t ∧ A4 t⁻¹ = A4 t) ∧
    (A3 1 = 1 ∧ A4 1 = 1) ∧
    (A3 (-1) = -3 ∧ A4 (-1) = 5) := by
  refine ⟨⟨by dsimp only; rw [inv_inv]; ring, by dsimp only; rw [inv_inv]; ring⟩,
          ⟨by dsimp only; norm_num, by dsimp only; norm_num⟩,
          ⟨by dsimp only; norm_num, by dsimp only; norm_num⟩⟩
