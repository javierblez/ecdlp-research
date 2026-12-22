import Mathlib.Tactic

/-!
# Ford Circles, Soddy-Gosset `n`-Sphere Packings, and Paramodular Symplectic Group

Formalizes the universal Ford circle tangency theorem (Farey neighbors `|ps - qr| = 1`
give tangent circles of radii `1/(2q^2)` and `1/(2s^2)`), the universal Soddy-Gosset
`n`-dimensional sphere packing theorem `(-1, 2, 2, 3, ..., 3)`, and the paramodular
symplectic form `J_N` invariance over any commutative ring.
-/

/-- Universal Ford circle tangency: if `p * s - q * r = +1` or `-1`, then the Euclidean squared
    distance between `(p/q, 1/(2q^2))` and `(r/s, 1/(2s^2))` equals `(1/(2q^2) + 1/(2s^2))^2`! -/
theorem ford_circle_tangency {K : Type} [Field K] [CharZero K]
    (p q r s : K) (hq : q ≠ 0) (hs : s ≠ 0)
    (hfarey : (p * s - q * r) ^ 2 = 1) :
    let x1 := p / q; let y1 := 1 / (2 * q ^ 2)
    let x2 := r / s; let y2 := 1 / (2 * s ^ 2)
    (x1 - x2) ^ 2 + (y1 - y2) ^ 2 = (y1 + y2) ^ 2 := by
  dsimp only
  have h1 : (p / q - r / s) ^ 2 = (p * s - q * r) ^ 2 / (q ^ 2 * s ^ 2) := by
    field_simp [hq, hs]
  rw [h1, hfarey]
  field_simp [hq, hs]
  ring

/-- Universal Soddy-Gosset `n`-dimensional mutually tangent sphere packing law:
    `(-1, 2, 2, 3, ..., 3)` (`n - 1` copies of `3`) satisfies `(sum k_i)^2 = n * sum k_i^2` for ALL `n >= 2`! -/
theorem soddy_gosset_n_dim_universal {R : Type} [CommRing R] (n : R) :
    let sumK := (-1 : R) + 2 + 2 + (n - 1) * 3
    let sumSq := (-1 : R) ^ 2 + 2 ^ 2 + 2 ^ 2 + (n - 1) * 3 ^ 2
    sumK ^ 2 = n * sumSq := by
  dsimp only
  ring

/-- Exact 3D Soddy-Gosset Apollonian ball packing `(n = 3)` integral quadruples/quintuples. -/
theorem soddy_gosset_3d_quintuples :
    let ok5 (a b c d e : ℤ) :=
      (a + b + c + d + e) ^ 2 = 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2)
    ok5 (-1) 2 2 3 3 ∧ ok5 (-1) 2 3 3 5 ∧ ok5 0 0 1 1 1 := by
  refine ⟨by norm_num, by norm_num, by norm_num⟩

/-- Universal Soddy-Gosset 3D Vieta flip: replacing sphere `e` by `e' = a + b + c + d - e` preserves tangency! -/
theorem soddy_gosset_3d_vieta_flip {R : Type} [CommRing R] (a b c d e : R)
    (h : (a + b + c + d + e) ^ 2 = 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e ^ 2)) :
    let e' := a + b + c + d - e
    (a + b + c + d + e') ^ 2 = 3 * (a ^ 2 + b ^ 2 + c ^ 2 + d ^ 2 + e' ^ 2) := by
  dsimp only
  linear_combination h

/-- Paramodular symplectic matrix polarization `P_N` of type `(1, N)` has determinant `N^2`
    and invariant skew-symmetry `P_N^T = -P_N`. -/
theorem paramodular_symplectic_form (N : ℤ) :
    let PN : Matrix (Fin 4) (Fin 4) ℤ :=
      Matrix.of ![![0, 0, 1, 0], ![0, 0, 0, N], ![-1, 0, 0, 0], ![0, -N, 0, 0]]
    PN.transpose = -PN ∧ PN.det = N ^ 2 := by
  intro PN
  refine ⟨?_, ?_⟩
  · ext i j
    fin_cases i <;> fin_cases j <;> simp [PN]
  · rw [Matrix.det_succ_row_zero]
    simp only [Fin.sum_univ_four, Fin.isValue, Matrix.submatrix_apply, Fin.succAbove,
      Matrix.det_fin_three]
    norm_num [PN, Matrix.of_apply]
    ring
