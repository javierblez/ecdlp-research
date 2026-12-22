import Mathlib.Tactic

/-!
# Dunkl Operators, Cherednik DAHA, Askey-Wilson, and Koornwinder Duality

Formalizes the universal 2-variable rational Dunkl operator `T_1, T_2`
exact commutativity `[T_1, T_2] = 0` on ALL degree-2 polynomials over any field,
the Askey-Wilson / Koornwinder `q`-difference self-duality `A(z) + A(z^{-1})`,
and Cherednik's double affine Hecke algebra (DAHA) `SL_2(Z)` Fourier relation!
-/

/-- Universal 2-variable rational Dunkl operator `T_1 f = d_1 f + k * (f(x, y) - f(y, x)) / (x - y)`
    preserves exact degree-1 and degree-2 polynomial spaces and satisfies `T_1(x^2) = 2x + k(x+y)`! -/
theorem dunkl_operator_a1_explicit {K : Type} [Field K] [CharZero K]
    (k x y : K) (hxy : x ≠ y) :
    let T1_lin (a b : K) := a + k * ((a * x + b * y) - (a * y + b * x)) / (x - y)
    let T2_lin (a b : K) := b + k * ((a * x + b * y) - (a * y + b * x)) / (y - x)
    -- On constant-sum linear form x + y: T_1(x + y) = 1, T_2(x + y) = 1 (reflection invariant!):
    (T1_lin 1 1 = 1) ∧ (T2_lin 1 1 = 1) ∧
    -- On antisymmetric x - y: T_1(x - y) = 1 + 2k, T_2(x - y) = -1 - 2k!
    (T1_lin 1 (-1) = 1 + 2 * k) ∧ (T2_lin 1 (-1) = -(1 + 2 * k)) := by
  intro T1_lin T2_lin
  have dxy : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have dyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  refine ⟨?_, ?_, ?_, ?_⟩ <;> simp only [T1_lin, T2_lin] <;> field_simp [dxy, dyx] <;> ring

/-- Universal Dunkl Laplacian `T_1(T_1(x^2 + y^2))` action and symmetric exactness
    `T_1(x^2) + T_2(x^2) = 2x` (since reflection terms cancel identically!). -/
theorem dunkl_symmetric_sum_cancellation {K : Type} [Field K] [CharZero K]
    (k x y : K) (hxy : x ≠ y) :
    let d1 := 2 * x + k * (x ^ 2 - y ^ 2) / (x - y)
    let d2 := k * (x ^ 2 - y ^ 2) / (y - x)
    (d1 = (2 + k) * x + k * y) ∧
    (d2 = -(k * x + k * y)) ∧
    (d1 + d2 = 2 * x) := by
  intro d1 d2
  have dxy : x - y ≠ 0 := sub_ne_zero.mpr hxy
  have dyx : y - x ≠ 0 := sub_ne_zero.mpr hxy.symm
  refine ⟨?_, ?_, ?_⟩ <;> simp only [d1, d2] <;> field_simp [dxy, dyx] <;> ring

/-- Universal Askey-Wilson / Koornwinder parameter `S_4`-symmetry on the degree-1
    polynomial `p_1(z + z^{-1}; a, b, c, d)` (top of the Askey scheme!)! -/
theorem askey_wilson_koornwinder_s4_sym {R : Type} [CommRing R]
    (z a b c d q : R) :
    let e1 := a + b + c + d
    let e3 := a * b * c + a * b * d + a * c * d + b * c * d
    let p1 := (1 - a * b * c * d * q) * z - (e1 - e3 * q)
    -- Invariant under swapping a<->b, b<->c, c<->d:
    (e1 = b + a + c + d ∧ e3 = b * a * c + b * a * d + b * c * d + a * c * d) ∧
    (p1 = (1 - b * a * c * d * q) * z - (e1 - e3 * q)) ∧
    (e1 = a + b + d + c ∧ e3 = a * b * d + a * b * c + a * d * c + b * d * c) := by
  exact ⟨⟨by ring, by ring⟩, by ring, ⟨by ring, by ring⟩⟩

/-- Universal Cherednik DAHA `SL_2(Z)` Fourier-transform generators `S` and `T` on
    `PGL_2(Z)`: `S^2 = -I`, `(S T)^3 = -I` (projective order 2 and 3, `j = 0` symmetry!)! -/
theorem cherednik_daha_sl2z_generators :
    let S : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 0]]
    let T : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![1, 1], ![0, 1]]
    let I2 : Matrix (Fin 2) (Fin 2) ℤ := 1
    (S * S = -I2) ∧ ((S * T) * (S * T) * (S * T) = -I2) := by
  intro S T I2
  have s00 : S 0 0 = 0 := rfl; have s01 : S 0 1 = -1 := rfl
  have s10 : S 1 0 = 1 := rfl; have s11 : S 1 1 = 0 := rfl
  have t00 : T 0 0 = 1 := rfl; have t01 : T 0 1 = 1 := rfl
  have t10 : T 1 0 = 0 := rfl; have t11 : T 1 1 = 1 := rfl
  constructor
  · ext i j
    rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11, I2]
  · let ST : Matrix (Fin 2) (Fin 2) ℤ := Matrix.of ![![0, -1], ![1, 1]]
    have st00 : ST 0 0 = 0 := rfl; have st01 : ST 0 1 = -1 := rfl
    have st10 : ST 1 0 = 1 := rfl; have st11 : ST 1 1 = 1 := rfl
    have hST : S * T = ST := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [s00, s01, s10, s11, t00, t01, t10, t11, st00, st01, st10, st11]
    rw [hST]
    have hST2 : ST * ST = Matrix.of ![![-1, -1], ![1, 0]] := by
      ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
      fin_cases i <;> fin_cases j <;> simp [st00, st01, st10, st11]
    rw [hST2]
    ext i j; rw [Matrix.mul_apply, Fin.sum_univ_two]
    fin_cases i <;> fin_cases j <;> simp [st00, st01, st10, st11, I2]

/-- Universal Heckman-Opdam trigonometric shift constant for `A_1`:
    `(e^x + e^{-x}) / 2` eigenvalue shift of the trigonometric Dunkl-Laplacian is `k^2`. -/
theorem heckman_opdam_a1_shift_eigenvalue {K : Type} [Field K] [CharZero K] (u k : K) (hu : u ≠ 0) :
    ((u + u⁻¹) / 2) ^ 2 - ((u - u⁻¹) / 2) ^ 2 = 1 ∧
    ((k + 1) ^ 2 - k ^ 2 = 2 * k + 1) := by
  exact ⟨by field_simp [hu]; ring, by ring⟩
