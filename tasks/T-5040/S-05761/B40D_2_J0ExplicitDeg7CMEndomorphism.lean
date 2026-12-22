import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B40D_2

def endo2MinusW {F : Type*} [Field F] (b ω x y : F) : F × F :=
  let t1 := 4 * (2 + 3 * ω) * b / 7
  let c1 := 4 * (11 + 12 * ω) * b
  let c0 := 16 * (1 + 3 * ω) * b ^ 2
  let α := 2 - ω
  let t := x ^ 3
  let den := t - t1
  let ex := x * (t ^ 2 + c1 * t + c0) / (α ^ 2 * den ^ 2)
  let ey := y * (t ^ 3 - (2 * c1 + 7 * t1) * t ^ 2 - (5 * c0 + 4 * c1 * t1) * t - c0 * t1) /
      (α ^ 3 * den ^ 3)
  (ex, ey)

def j0Dbl {F : Type*} [Field F] (x y : F) : F × F :=
  let s := (3 * x ^ 2) / (2 * y)
  let x3 := s ^ 2 - 2 * x
  (x3, s * (x - x3) - y)

def j0Add {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F × F :=
  let s := (y2 - y1) / (x2 - x1)
  let x3 := s ^ 2 - x1 - x2
  (x3, s * (x1 - x3) - y1)

/-- Explicit Degree-7 `j = 0` CM Endomorphism `φ_{2-ω}(x, y) = [2]P - φ(P)` on `y^2 = x^3 + b`:
    Twist-Free Closure, CM Commutation & Exact Affine Group-Law Realization Theorem. -/
theorem j0_explicit_deg7_cm_endomorphism_2minusw {F : Type*} [Field F]
    (b ω : F) (h2 : (2 : F) ≠ 0) (h7 : (7 : F) ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) :
    let t1 := 4 * (2 + 3 * ω) * b / 7
    (∀ x y : F, y ^ 2 = x ^ 3 + b → x ^ 3 ≠ t1 →
      let (ex, ey) := endo2MinusW b ω x y
      ey ^ 2 = ex ^ 3 + b) ∧
    (∀ x y : F,
      endo2MinusW b ω (ω * x) y = (ω * (endo2MinusW b ω x y).1, (endo2MinusW b ω x y).2) ∧
      endo2MinusW b ω x (-y) = ((endo2MinusW b ω x y).1, -(endo2MinusW b ω x y).2)) ∧
    (∀ x y : F, y ^ 2 = x ^ 3 + b → y ≠ 0 → x ^ 3 ≠ t1 → (j0Dbl x y).1 ≠ ω * x →
      endo2MinusW b ω x y = j0Add (j0Dbl x y).1 (j0Dbl x y).2 (ω * x) (-y)) := by
  dsimp only
  have hω2 : ω ^ 2 = -ω - 1 := by
    calc ω ^ 2 = (ω ^ 2 + ω + 1) - ω - 1 := by ring
      _ = 0 - ω - 1 := by rw [hω]
      _ = -ω - 1 := by ring
  have hω3 : ω ^ 3 = 1 := by
    calc ω ^ 3 = (ω - 1) * (ω ^ 2 + ω + 1) + 1 := by ring
      _ = 1 := by rw [hω]; ring
  have hω4 : ω ^ 4 = ω := by rw [show ω ^ 4 = ω ^ 3 * ω by ring, hω3, one_mul]
  have hω5 : ω ^ 5 = -ω - 1 := by rw [show ω ^ 5 = ω ^ 3 * ω ^ 2 by ring, hω3, one_mul, hω2]
  have hω6 : ω ^ 6 = 1 := by rw [show ω ^ 6 = (ω ^ 3) ^ 2 by ring, hω3, one_pow]
  have hω7 : ω ^ 7 = ω := by rw [show ω ^ 7 = ω ^ 6 * ω by ring, hω6, one_mul]
  have hω8 : ω ^ 8 = -ω - 1 := by rw [show ω ^ 8 = ω ^ 6 * ω ^ 2 by ring, hω6, one_mul, hω2]
  have hω9 : ω ^ 9 = 1 := by rw [show ω ^ 9 = (ω ^ 3) ^ 3 by ring, hω3, one_pow]
  have hω10 : ω ^ 10 = ω := by rw [show ω ^ 10 = ω ^ 9 * ω by ring, hω9, one_mul]
  have hω11 : ω ^ 11 = -ω - 1 := by rw [show ω ^ 11 = ω ^ 9 * ω ^ 2 by ring, hω9, one_mul, hω2]
  have hω12 : ω ^ 12 = 1 := by rw [show ω ^ 12 = (ω ^ 3) ^ 4 by ring, hω3, one_pow]
  have hα : 2 - ω ≠ 0 := by
    intro h0
    have hmul : (2 - ω) * (3 + ω) = 7 := by
      calc (2 - ω) * (3 + ω) = 7 - (ω ^ 2 + ω + 1) := by ring
        _ = 7 := by rw [hω]; ring
    rw [h0, zero_mul] at hmul
    exact h7 hmul.symm
  have hα2 : (2 - ω) ^ 2 = 3 - 5 * ω := by
    calc (2 - ω) ^ 2 = (ω ^ 2 + ω + 1) + (3 - 5 * ω) := by ring
      _ = 3 - 5 * ω := by rw [hω]; ring
  have hα3 : (2 - ω) ^ 3 = 1 - 18 * ω := by
    rw [show (2 - ω) ^ 3 = (2 - ω) ^ 2 * (2 - ω) by ring, hα2]
    ring_nf; simp only [hω2]; ring
  have hα6 : (2 - ω) ^ 6 = -323 - 360 * ω := by
    rw [show (2 - ω) ^ 6 = ((2 - ω) ^ 3) ^ 2 by ring, hα3]
    ring_nf; simp only [hω2]; ring
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  refine ⟨?_, ?_, ?_⟩
  · intro x y hon hden
    unfold endo2MinusW; dsimp only
    set α := 2 - ω
    set D := x ^ 3 - 4 * (2 + 3 * ω) * b / 7
    have hD : D ≠ 0 := sub_ne_zero.mpr hden
    have hαne : α ≠ 0 := hα
    field_simp [hαne, hD]
    have hα6' : α ^ 6 = -323 - 360 * ω := hα6
    rw [hα6']
    dsimp only [D]
    field_simp [h7]
    ring_nf
    simp only [hon, hω2, hω3, hω4, hω5, hω6, hω7]
    ring
  · intro x y
    unfold endo2MinusW; dsimp only
    have hωx : (ω * x) ^ 3 = x ^ 3 := by
      calc (ω * x) ^ 3 = ω ^ 3 * x ^ 3 := by ring
        _ = 1 * x ^ 3 := by rw [hω3]
        _ = x ^ 3 := one_mul _
    constructor
    · rw [hωx]; apply Prod.ext <;> ring
    · apply Prod.ext <;> ring
  · intro x y hon hy hden hne_x
    have hx_ne : x ≠ 0 := by
      intro hx0
      have : (j0Dbl x y).1 = ω * x := by
        unfold j0Dbl; rw [hx0]; simp
      exact hne_x this
    have hsub : x ^ 3 - 4 * (2 + 3 * ω) * b / 7 ≠ 0 := sub_ne_zero.mpr hden
    have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
    have hx2 : (j0Dbl x y).1 = x * (x ^ 3 - 8 * b) / (4 * y ^ 2) := by
      unfold j0Dbl; dsimp only; field_simp [h2, h4, hy]; ring_nf; simp only [hon]; ring
    have hy2 : (j0Dbl x y).2 = (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3) := by
      unfold j0Dbl; dsimp only
      have hsub2 : x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) = 3 * x * (x ^ 3 + 4 * b) / (4 * y ^ 2) := by
        have := hx2; unfold j0Dbl at this; dsimp only at this
        rw [this]; field_simp [h4, hy]; ring_nf; simp only [hon]; ring
      rw [hsub2]; field_simp [h2, h4, h8, hy]; ring_nf; simp only [hy4]; ring
    have hdx_eq : ω * x - (j0Dbl x y).1 =
        x * ((4 * ω - 1) * x ^ 3 + 4 * (ω + 2) * b) / (4 * y ^ 2) := by
      rw [hx2]; field_simp [h4, hy]; ring_nf; simp only [hon]; ring
    have hdx_fac : (4 * ω - 1) * x ^ 3 + 4 * (ω + 2) * b =
        (4 * ω - 1) * (x ^ 3 - 4 * (2 + 3 * ω) * b / 7) := by
      field_simp [h7]; ring_nf; simp only [hω2]; ring
    have h4ω1 : 4 * ω - 1 ≠ 0 := by
      intro h0
      exact hne_x (by
        have hdx0 : ω * x - (j0Dbl x y).1 = 0 := by rw [hdx_eq, hdx_fac, h0]; simp
        exact (sub_eq_zero.mp hdx0).symm)
    have hdy_eq : -y - (j0Dbl x y).2 = -(9 * x ^ 6 + 36 * b * x ^ 3) / (8 * y ^ 3) := by
      rw [hy2]; field_simp [h8, hy]; ring_nf; simp only [hy4]; ring
    have hslope : (-y - (j0Dbl x y).2) / (ω * x - (j0Dbl x y).1) =
        -(9 * x ^ 2 * (x ^ 3 + 4 * b)) / (2 * y * (4 * ω - 1) * (x ^ 3 - 4 * (2 + 3 * ω) * b / 7)) := by
      rw [hdy_eq, hdx_eq, hdx_fac]
      field_simp [h2, h4, h8, hx_ne, hy, h4ω1, hsub]; ring
    unfold endo2MinusW j0Add; dsimp only
    rw [hslope, hx2, hy2]
    set α := 2 - ω
    set D := x ^ 3 - 4 * (2 + 3 * ω) * b / 7
    set W := 4 * ω - 1
    have hαne : α ≠ 0 := hα
    have hDne : D ≠ 0 := hsub
    have hWne : W ≠ 0 := h4ω1
    have hα2' : α ^ 2 = 3 - 5 * ω := hα2
    have hα3' : α ^ 3 = 1 - 18 * ω := hα3
    apply Prod.ext
    · field_simp [h2, h4, hαne, hy, hWne, hDne]
      rw [hα2']
      dsimp only [D, W]
      field_simp [h7]
      ring_nf; simp only [hon, hω2, hω3, hω4, hω5, hω6, hω7]; ring
    · field_simp [h2, h4, h8, hαne, hy, hWne, hDne]
      rw [hα3']
      dsimp only [D, W]
      field_simp [h7]
      ring_nf; simp only [hon, hy4, hω2, hω3, hω4, hω5, hω6, hω7]; ring

end B40D_2
