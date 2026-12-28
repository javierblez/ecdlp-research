import Mathlib.Tactic

namespace ECDLP.R1081

def OnTwEd {K : Type} [Field K] (a d u v : K) : Prop :=
  a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2

def OnMont {K : Type} [Field K] (A B x y : K) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

def montA {K : Type} [Field K] (a d : K) : K :=
  2 * (a + d) / (a - d)

def montB {K : Type} [Field K] (a d : K) : K :=
  4 / (a - d)

def edToMontX {K : Type} [Field K] (v : K) : K :=
  (1 + v) / (1 - v)

def edToMontY {K : Type} [Field K] (u v : K) : K :=
  (1 + v) / ((1 - v) * u)

theorem H1 {K : Type} [Field K] {a d u v : K}
    (ha : a - d ≠ 0) (hu : u ≠ 0) (hv : 1 - v ≠ 0)
    (h : OnTwEd a d u v) :
    OnMont (montA a d) (montB a d) (edToMontX v) (edToMontY u v) := by
  have h₁ : (1 - v) * (1 + v) = u ^ 2 * (a - d * v ^ 2) := by
    calc
      (1 - v) * (1 + v) = 1 - v ^ 2 := by ring
      _ = a * u ^ 2 - d * u ^ 2 * v ^ 2 := by
        calc
          1 - v ^ 2 = (1 + d * u ^ 2 * v ^ 2) - v ^ 2 - d * u ^ 2 * v ^ 2 := by ring
          _ = (a * u ^ 2 + v ^ 2) - v ^ 2 - d * u ^ 2 * v ^ 2 := by rw [h]
          _ = a * u ^ 2 - d * u ^ 2 * v ^ 2 := by ring
      _ = u ^ 2 * (a - d * v ^ 2) := by ring

  have h₂ : OnMont (montA a d) (montB a d) (edToMontX v) (edToMontY u v) := by
    rw [OnMont, montA, montB, edToMontX, edToMontY]
    have h₃ : (1 - v) * u ≠ 0 := mul_ne_zero hv hu
    have h₄ : (a - d : K) ≠ 0 := ha
    have h₅ : (a - d) * (1 - v) ^ 3 * u ^ 2 ≠ 0 := by
      have h₅₁ : (a - d) * (1 - v) ^ 3 ≠ 0 := by
        apply mul_ne_zero
        · exact h₄
        · exact pow_ne_zero 3 hv
      have h₅₂ : u ^ 2 ≠ 0 := pow_ne_zero 2 hu
      exact mul_ne_zero h₅₁ h₅₂

    -- LHS·D = 4·(1+v)²·(1−v) where D = (a−d)·(1−v)³·u²
    have h₆ : ((4 : K) / (a - d)) * (((1 + v) / ((1 - v) * u)) ^ 2) * ((a - d) * (1 - v) ^ 3 * u ^ 2) = (4 : K) * (1 + v) ^ 2 * (1 - v) := by
      field_simp [h₄, hv, h₃]
      <;> ring_nf
      <;> ring

    -- RHS·D = 4·u²·(1+v)·(a−d·v²)
    have h₇ : (((1 + v) / (1 - v)) ^ 3 + (2 * (a + d) / (a - d)) * ((1 + v) / (1 - v)) ^ 2 + (1 + v) / (1 - v)) * ((a - d) * (1 - v) ^ 3 * u ^ 2) = (4 : K) * u ^ 2 * (1 + v) * (a - d * v ^ 2) := by
      field_simp [h₄, hv, h₃]
      <;> ring_nf
      <;> ring

    -- LHS·D = RHS·D using h₁
    have h₈ : (((4 : K) / (a - d)) * (((1 + v) / ((1 - v) * u)) ^ 2)) * ((a - d) * (1 - v) ^ 3 * u ^ 2) = (((1 + v) / (1 - v)) ^ 3 + (2 * (a + d) / (a - d)) * ((1 + v) / (1 - v)) ^ 2 + (1 + v) / (1 - v)) * ((a - d) * (1 - v) ^ 3 * u ^ 2) := by
      calc
        (((4 : K) / (a - d)) * (((1 + v) / ((1 - v) * u)) ^ 2)) * ((a - d) * (1 - v) ^ 3 * u ^ 2)
          = (4 : K) * (1 + v) ^ 2 * (1 - v) := by rw [h₆]
        _ = (4 : K) * (1 + v) * ((1 - v) * (1 + v)) := by ring
        _ = (4 : K) * (1 + v) * (u ^ 2 * (a - d * v ^ 2)) := by rw [h₁]
        _ = (4 : K) * u ^ 2 * (1 + v) * (a - d * v ^ 2) := by ring
        _ = (((1 + v) / (1 - v)) ^ 3 + (2 * (a + d) / (a - d)) * ((1 + v) / (1 - v)) ^ 2 + (1 + v) / (1 - v)) * ((a - d) * (1 - v) ^ 3 * u ^ 2) := by
          rw [h₇]

    -- Cancel D ≠ 0 to obtain LHS = RHS
    have h₉ : ((4 : K) / (a - d)) * (((1 + v) / ((1 - v) * u)) ^ 2) = (((1 + v) / (1 - v)) ^ 3 + (2 * (a + d) / (a - d)) * ((1 + v) / (1 - v)) ^ 2 + (1 + v) / (1 - v)) := by
      apply mul_right_cancel₀ h₅
      exact h₈
    exact h₉

  exact h₂

end ECDLP.R1081
