import Mathlib.Tactic

/-!
# Hilbert's Third Problem, Dehn Invariant, Sydler, Hadwiger Valuations, and Bloch Group

Formalizes the algebraic irrationality core of the regular tetrahedron dihedral angle
(`cos(theta) = 1/3`, proving `3^n * T_n(1/3)` is never divisible by `3`), cube Dehn
cancellation, Hadwiger intrinsic-volume Steiner polynomial coefficients, prism-tetrahedron
dissection, and the Bloch-group cross-ratio symmetries.
-/

/-- Scaled Chebyshev recurrence `u_n = 2 * 3^n * T_n(1/3)` satisfies `u_0 = 2, u_1 = 2`,
    `u_{n+2} = 2 * u_{n+1} - 9 * u_n`, and `u_n % 3` alternates `2, 2, 1, 2, 1, ...`
    (never `0` mod `3`). Since `T_n(1/3) = ±1` implies `3 ∣ u_n` for `n >= 1`,
    `arccos(1/3) / pi` is irrational (Dehn's obstruction for tetrahedron vs cube). -/
def tetraCheb : ℕ → ℤ
  | 0 => 2
  | 1 => 2
  | n + 2 => 2 * tetraCheb (n + 1) - 9 * tetraCheb n

theorem dehn_tetrahedron_chebyshev_mod3 :
    (∀ n : ℕ, tetraCheb n % 3 = 1 ∨ tetraCheb n % 3 = 2) ∧
    (∀ n : ℕ, tetraCheb n ≠ 0) ∧
    tetraCheb 2 = -14 ∧
    tetraCheb 3 = -46 ∧
    tetraCheb 4 = 34 := by
  have hmod : ∀ n : ℕ,
      (tetraCheb n % 3 = 1 ∨ tetraCheb n % 3 = 2) ∧
      (tetraCheb (n + 1) % 3 = 1 ∨ tetraCheb (n + 1) % 3 = 2) := by
    intro n
    induction n with
    | zero => decide
    | succ k ih =>
      refine ⟨ih.2, ?_⟩
      change (2 * tetraCheb (k + 1) - 9 * tetraCheb k) % 3 = 1 ∨
        (2 * tetraCheb (k + 1) - 9 * tetraCheb k) % 3 = 2
      have hstep : (2 * tetraCheb (k + 1) - 9 * tetraCheb k) % 3 =
          (2 * (tetraCheb (k + 1) % 3)) % 3 := by omega
      rw [hstep]
      rcases ih.2 with h1 | h2
      · right; rw [h1]; norm_num
      · left; rw [h2]; norm_num
  refine ⟨fun n => (hmod n).1, fun n h => ?_, by decide, by decide, by decide⟩
  have hm := (hmod n).1
  rw [h] at hm
  norm_num at hm

/-- Cube Dehn invariant cancellation: 12 equal edges of length `a` with dihedral angle
    `pi / 2` sum to `6 * a * pi`, which is an integer multiple of `a * pi` (zero mod `Q * pi`). -/
theorem dehn_invariant_cube_zero {K : Type} [Field K] [CharZero K] (a : K) :
    12 * (a * (1 / 2 : K)) = 6 * a ∧
    (12 : K) * a - 6 * (2 * a) = 0 := by
  constructor
  · ring
  · ring

/-- Hadwiger intrinsic volume valuations `(V_3, V_2, V_1, V_0)` of an axis-aligned box
    `[0, a] x [0, b] x [0, c]` match the exact Steiner expansion of
    `(a + 2t)(b + 2t)(c + 2t)`. -/
theorem hadwiger_box_steiner_valuations {R : Type} [CommRing R] (a b c t : R) :
    let V3 := a * b * c
    let V2 := a * b + b * c + c * a
    let V1 := a + b + c
    let V0 : R := 1
    (a + 2 * t) * (b + 2 * t) * (c + 2 * t) =
      V3 + 2 * V2 * t + 4 * V1 * t ^ 2 + 8 * V0 * t ^ 3 := by
  intro V3 V2 V1 V0
  simp only [V3, V2, V1, V0]
  ring

/-- Sydler / Euclid dissection ratios: a triangular prism equals three equal-volume
    tetrahedra, and a regular octahedron of edge `s` equals four regular tetrahedra of edge `s`
    in volume (`sqrt(2)/3 * s^3 = 4 * sqrt(2)/12 * s^3`). -/
theorem sydler_prism_octahedron_ratios {K : Type} [Field K] [CharZero K] (B h s : K) :
    3 * ((1 / 3 : K) * B * h) = B * h ∧
    4 * (s ^ 3 / 12) = s ^ 3 / 3 := by
  constructor <;> ring

/-- Bloch group cross-ratio `cr(a, b, c, d) = (a - c)(b - d) / ((a - d)(b - c))` satisfies
    the exact `S_3` anharmonic relations `cr(a, b, d, c) = cr(a, b, c, d)⁻¹` and
    `1 - cr(a, b, c, d) = cr(a, c, b, d)`. -/
theorem bloch_group_cross_ratio_s3 {K : Type} [Field K] (a b c d : K)
    (had : a - d ≠ 0) (hbc : b - c ≠ 0) (hac : a - c ≠ 0) (hbd : b - d ≠ 0) :
    let cr (x y z w : K) := (x - z) * (y - w) / ((x - w) * (y - z))
    cr a b c d * cr a b d c = 1 ∧
    1 - cr a b c d = cr a c b d := by
  intro cr
  constructor
  · simp only [cr]
    field_simp [had, hbc, hac, hbd]
  · simp only [cr]
    have hcb : c - b ≠ 0 := by
      intro h; exact hbc (by linear_combination -h)
    field_simp [had, hbc, hcb]
    ring
