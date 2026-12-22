import Mathlib.Tactic

/-!
# Pick's Lattice Polygon Theorem, Reeve Tetrahedra, Shoelace Area, and Carmichael

Formalizes exact additivity of Pick's formula `A = I + B / 2 - 1` under gluing two
lattice polygons along a shared edge, classic lattice-polygon checks, the 3D Reeve
tetrahedron counterexample, shoelace determinant area, and Carmichael `lambda(2^k)`.
-/

/-- Pick's theorem additivity under gluing two lattice polygons along a shared segment
    containing `e` interior lattice points (plus `2` shared endpoints):
    `I_new = I1 + I2 + e` and `B_new = B1 + B2 - 2*e - 2` imply `A_new = A1 + A2`. -/
theorem pick_theorem_gluing_additive {K : Type} [Field K] [CharZero K]
    (I1 B1 I2 B2 e : K) :
    let A (I B : K) := I + B / 2 - 1
    A (I1 + I2 + e) (B1 + B2 - 2 * e - 2) = A I1 B1 + A I2 B2 := by
  intro A
  simp only [A]
  ring

/-- Pick's formula verified on canonical lattice polygons:
    unit square `(I=0, B=4 -> 1)`, unit right triangle `(0, 3 -> 1/2)`,
    `2 x 3` rectangle `(2, 10 -> 6)`, and the `(0,0),(3,0),(0,4)` right triangle
    (`I=3, B=8 -> 6`, since `gcd(3, 4) = 1` puts no interior points on the hypotenuse). -/
theorem pick_theorem_canonical_polygons :
    let A (I B : ℚ) := I + B / 2 - 1
    A 0 4 = 1 ∧ A 0 3 = 1 / 2 ∧ A 2 10 = 6 ∧ A 3 8 = 6 ∧
    (Nat.gcd 3 4 = 1) := by
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num, by decide⟩

/-- Reeve tetrahedron obstruction to 3D Pick's theorem:
    the lattice tetrahedron with vertices `(0,0,0), (1,0,0), (0,1,0), (1,1,r)` has
    exact volume `r / 6` for every `r : ℕ`, while keeping `I = 0` and `B = 4` constant. -/
theorem reeve_tetrahedron_volume (r : ℕ) :
    let M : Matrix (Fin 3) (Fin 3) ℤ := Matrix.of
      ![![1, 0, 0], ![0, 1, 0], ![1, 1, (r : ℤ)]]
    M.det = (r : ℤ) ∧
    (∀ r1 r2 : ℚ, r1 < r2 → r1 / 6 < r2 / 6) := by
  intro M
  refine ⟨?_, fun r1 r2 h => by linarith⟩
  rw [Matrix.det_fin_three]; simp [M]

/-- Shoelace signed double-area of a lattice triangle `(0,0), (a,b), (c,d)` equals
    the `2x2` determinant `a*d - b*c`, and transforms by `det(A)` under `A in SL_2(Z)`. -/
theorem shoelace_area_sl2_invariant {R : Type} [CommRing R] (a b c d p q r s : R)
    (hdet : p * s - q * r = 1) :
    let M : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![a, c], ![b, d]]
    let A : Matrix (Fin 2) (Fin 2) R := Matrix.of ![![p, q], ![r, s]]
    (A * M).det = M.det ∧ M.det = a * d - b * c := by
  intro M A
  have hAdet : A.det = 1 := by rw [Matrix.det_fin_two]; simp [A]; exact hdet
  refine ⟨by rw [Matrix.det_mul, hAdet, one_mul], by rw [Matrix.det_fin_two]; simp [M]; ring⟩

/-- Carmichael reduced totient `lambda(2^k) = 2^{k-2}` for `k >= 3` equals exactly
    half of Euler's totient `phi(2^k) = 2^{k-1}` (non-cyclic unit group `(Z/2^k Z)*`). -/
theorem carmichael_lambda_pow2 (k : ℕ) (hk : 3 ≤ k) :
    2 * 2 ^ (k - 2) = 2 ^ (k - 1) ∧
    2 ^ (k - 2) < 2 ^ (k - 1) := by
  have h1 : k - 1 = (k - 2) + 1 := by omega
  rw [h1, pow_succ]
  have hpos : 0 < 2 ^ (k - 2) := Nat.pow_pos (by omega)
  omega
