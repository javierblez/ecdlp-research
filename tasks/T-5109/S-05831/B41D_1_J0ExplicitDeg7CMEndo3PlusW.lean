import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B41D_1

def endo3PlusW {F : Type*} [Field F] (b ω x y : F) : F × F :=
  let t2 := -4 * (1 + 3 * ω) * b / 7
  let d1 := -4 * (1 + 12 * ω) * b
  let d0 := -16 * (2 + 3 * ω) * b ^ 2
  let β := 3 + ω
  let t := x ^ 3
  let den := t - t2
  let ex := x * (t ^ 2 + d1 * t + d0) / (β ^ 2 * den ^ 2)
  let ey := y * (t ^ 3 - (2 * d1 + 7 * t2) * t ^ 2 - (5 * d0 + 4 * d1 * t2) * t - d0 * t2) /
      (β ^ 3 * den ^ 3)
  (ex, ey)

def j0Dbl {F : Type*} [Field F] (x y : F) : F × F :=
  let s := (3 * x ^ 2) / (2 * y)
  let x3 := s ^ 2 - 2 * x
  (x3, s * (x - x3) - y)

def j0Add {F : Type*} [Field F] (x1 y1 x2 y2 : F) : F × F :=
  let s := (y2 - y1) / (x2 - x1)
  let x3 := s ^ 2 - x1 - x2
  (x3, s * (x1 - x3) - y1)

/-- Explicit Conjugate Degree-7 `j = 0` CM Endomorphism `φ_{3+ω}(x, y) = [2]P - φ^2(P) = [3]P + φ(P)`
    on `y^2 = x^3 + b`: Twist-Free Closure, CM Commutation & Affine Realization Theorem. -/
theorem j0_explicit_deg7_cm_endomorphism_3plusw {F : Type*} [Field F]
    (b ω : F) (h2 : (2 : F) ≠ 0) (h7 : (7 : F) ≠ 0) (hω : ω ^ 2 + ω + 1 = 0) :
    let t2 := -4 * (1 + 3 * ω) * b / 7
    (∀ x y : F, y ^ 2 = x ^ 3 + b → x ^ 3 ≠ t2 →
      let (ex, ey) := endo3PlusW b ω x y
      ey ^ 2 = ex ^ 3 + b) ∧
    (∀ x y : F,
      endo3PlusW b ω (ω * x) y = (ω * (endo3PlusW b ω x y).1, (endo3PlusW b ω x y).2) ∧
      endo3PlusW b ω x (-y) = ((endo3PlusW b ω x y).1, -(endo3PlusW b ω x y).2)) ∧
    (∀ x y : F, y ^ 2 = x ^ 3 + b → y ≠ 0 → x ^ 3 ≠ t2 → (j0Dbl x y).1 ≠ ω ^ 2 * x →
      endo3PlusW b ω x y = j0Add (j0Dbl x y).1 (j0Dbl x y).2 (ω ^ 2 * x) (-y)) := by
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
  have hβ : 3 + ω ≠ 0 := by
    intro h0
    have hmul : (2 - ω) * (3 + ω) = 7 := by
      calc (2 - ω) * (3 + ω) = 7 - (ω ^ 2 + ω + 1) := by ring
        _ = 7 := by rw [hω]; ring
    rw [h0, mul_zero] at hmul
    exact h7 hmul.symm
  have hβ2 : (3 + ω) ^ 2 = 8 + 5 * ω := by
    calc (3 + ω) ^ 2 = (ω ^ 2 + ω + 1) + (8 + 5 * ω) := by ring
      _ = 8 + 5 * ω := by rw [hω]; ring
  have hβ3 : (3 + ω) ^ 3 = 19 + 18 * ω := by
    rw [show (3 + ω) ^ 3 = (3 + ω) ^ 2 * (3 + ω) by ring, hβ2]
    ring_nf; simp only [hω2]; ring
  have hβ6 : (3 + ω) ^ 6 = 37 + 360 * ω := by
    rw [show (3 + ω) ^ 6 = ((3 + ω) ^ 3) ^ 2 by ring, hβ3]
    ring_nf; simp only [hω2]; ring
  have h4 : (4 : F) ≠ 0 := by rw [show (4 : F) = 2 ^ 2 by ring]; exact pow_ne_zero 2 h2
  have h8 : (8 : F) ≠ 0 := by rw [show (8 : F) = 2 ^ 3 by ring]; exact pow_ne_zero 3 h2
  refine ⟨?_, ?_, ?_⟩
  · intro x y hon hden
    unfold endo3PlusW; dsimp only
    set β := 3 + ω
    set D := x ^ 3 - -4 * (1 + 3 * ω) * b / 7
    have hD : D ≠ 0 := sub_ne_zero.mpr hden
    have hβne : β ≠ 0 := hβ
    field_simp [hβne, hD]
    have hβ6' : β ^ 6 = 37 + 360 * ω := hβ6
    rw [hβ6']
    dsimp only [D]
    field_simp [h7]
    ring_nf
    simp only [hon, hω2, hω3, hω4, hω5, hω6, hω7]
    ring
  · intro x y
    unfold endo3PlusW; dsimp only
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
      have : (j0Dbl x y).1 = ω ^ 2 * x := by
        unfold j0Dbl; rw [hx0]; simp
      exact hne_x this
    have hsub : x ^ 3 - -4 * (1 + 3 * ω) * b / 7 ≠ 0 := sub_ne_zero.mpr hden
    have hy4 : y ^ 4 = (x ^ 3 + b) ^ 2 := by rw [show y ^ 4 = (y ^ 2) ^ 2 by ring, hon]
    have hx2 : (j0Dbl x y).1 = x * (x ^ 3 - 8 * b) / (4 * y ^ 2) := by
      unfold j0Dbl; dsimp only; field_simp [h2, h4, hy]; ring_nf; simp only [hon]; ring
    have hy2 : (j0Dbl x y).2 = (x ^ 6 + 20 * b * x ^ 3 - 8 * b ^ 2) / (8 * y ^ 3) := by
      unfold j0Dbl; dsimp only
      have hsub2 : x - ((3 * x ^ 2 / (2 * y)) ^ 2 - 2 * x) = 3 * x * (x ^ 3 + 4 * b) / (4 * y ^ 2) := by
        have := hx2; unfold j0Dbl at this; dsimp only at this
        rw [this]; field_simp [h4, hy]; ring_nf; simp only [hon]; ring
      rw [hsub2]; field_simp [h2, h4, h8, hy]; ring_nf; simp only [hy4]; ring
    have hdx_eq : ω ^ 2 * x - (j0Dbl x y).1 =
        x * ((4 * ω ^ 2 - 1) * x ^ 3 + 4 * (ω ^ 2 + 2) * b) / (4 * y ^ 2) := by
      rw [hx2]; field_simp [h4, hy]; ring_nf; simp only [hon]; ring
    have hdx_fac : (4 * ω ^ 2 - 1) * x ^ 3 + 4 * (ω ^ 2 + 2) * b =
        (4 * ω ^ 2 - 1) * (x ^ 3 - -4 * (1 + 3 * ω) * b / 7) := by
      field_simp [h7]; ring_nf; simp only [hω2, hω3]; ring
    have hW : 4 * ω ^ 2 - 1 ≠ 0 := by
      intro h0
      exact hne_x (by
        have hdx0 : ω ^ 2 * x - (j0Dbl x y).1 = 0 := by rw [hdx_eq, hdx_fac, h0]; simp
        exact (sub_eq_zero.mp hdx0).symm)
    have hdy_eq : -y - (j0Dbl x y).2 = -(9 * x ^ 6 + 36 * b * x ^ 3) / (8 * y ^ 3) := by
      rw [hy2]; field_simp [h8, hy]; ring_nf; simp only [hy4]; ring
    have hslope : (-y - (j0Dbl x y).2) / (ω ^ 2 * x - (j0Dbl x y).1) =
        -(9 * x ^ 2 * (x ^ 3 + 4 * b)) / (2 * y * (4 * ω ^ 2 - 1) * (x ^ 3 - -4 * (1 + 3 * ω) * b / 7)) := by
      rw [hdy_eq, hdx_eq, hdx_fac]
      field_simp [h2, h4, h8, hx_ne, hy, hW, hsub]; ring
    unfold endo3PlusW j0Add; dsimp only
    rw [hslope, hx2, hy2]
    set β := 3 + ω
    set D := x ^ 3 - -4 * (1 + 3 * ω) * b / 7
    set W := 4 * ω ^ 2 - 1
    have hβne : β ≠ 0 := hβ
    have hDne : D ≠ 0 := hsub
    have hWne : W ≠ 0 := hW
    have hβ2' : β ^ 2 = 8 + 5 * ω := hβ2
    have hβ3' : β ^ 3 = 19 + 18 * ω := hβ3
    have hWlin : W = -4 * ω - 5 := by dsimp only [W]; rw [hω2]; ring
    apply Prod.ext
    · field_simp [h2, h4, hβne, hy, hWne, hDne]
      rw [hβ2', hWlin]
      dsimp only [D]
      field_simp [h7]
      ring_nf; simp only [hon, hω2, hω3, hω4, hω5, hω6, hω7]; ring
    · field_simp [h2, h4, h8, hβne, hy, hWne, hDne]
      rw [hβ3', hWlin]
      dsimp only [D]
      field_simp [h7]
      ring_nf; simp only [hon, hy4, hω2, hω3, hω4, hω5, hω6, hω7]; ring

end B41D_1
