import Mathlib

namespace ECDLP.R1081

/-- # R1081 Step 3 (T-9714): Twisted Edwards <-> Montgomery negation-equivariance and exact
discriminant correspondence. Proves `H3` over an arbitrary field `K`, zero sorry, standard
axioms only. -/

def OnTwEd {K : Type*} [Field K] (a d : K) (u v : K) : Prop :=
  a * u ^ 2 + v ^ 2 = 1 + d * u ^ 2 * v ^ 2

def OnMont {K : Type*} [Field K] (A B : K) (x y : K) : Prop :=
  B * y ^ 2 = x ^ 3 + A * x ^ 2 + x

def montA {K : Type*} [Field K] (a d : K) : K := 2 * (a + d) / (a - d)
def montB {K : Type*} [Field K] (a d : K) : K := 4 / (a - d)

def edToMontX {K : Type*} [Field K] (a d : K) (u v : K) : K := (1 + v) / (1 - v)
def edToMontY {K : Type*} [Field K] (a d : K) (u v : K) : K := (1 + v) / ((1 - v) * u)

def montToEdU {K : Type*} [Field K] (x y : K) : K := x / y
def montToEdV {K : Type*} [Field K] (x y : K) : K := (x - 1) / (x + 1)

def H3 (K : Type*) [Field K] : Prop :=
  (∀ (a d u v : K), edToMontY a d (-u) v = - edToMontY a d u v) ∧
  (∀ (x y : K), montToEdU x (-y) = - montToEdU x y) ∧
  (∀ (a d : K), a - d ≠ 0 → (montA a d) ^ 2 - 4 = 16 * a * d / (a - d) ^ 2) ∧
  (∀ (a d : K), a - d ≠ 0 → montB a d * ((montA a d) ^ 2 - 4) = 64 * a * d / (a - d) ^ 3)

-- x / (-y) = -(x / y) in any field (Lean's total division: both sides 0 when y = 0)
lemma div_neg {K : Type*} [Field K] (x y : K) : x / (-y) = -(x / y) := by
  calc
    x / (-y) = x * (-y)⁻¹ := by field_simp
    _ = x * (-y⁻¹) := by rw [inv_neg]
    _ = -(x * y⁻¹) := by ring
    _ = -(x / y) := by rw [div_eq_mul_inv]

theorem edToMontY_neg {K : Type*} [Field K] {a d : K} (u v : K) :
    edToMontY a d (-u) v = - edToMontY a d u v := by
  calc
    edToMontY a d (-u) v = (1 + v) / ((1 - v) * (-u)) := rfl
    _ = (1 + v) / (-((1 - v) * u)) := by ring
    _ = -((1 + v) / ((1 - v) * u)) := by
      have h : (1 + v) / (-((1 - v) * u)) = -((1 + v) / ((1 - v) * u)) := by
        calc
          (1 + v) / (-((1 - v) * u)) = (1 + v) * (-((1 - v) * u))⁻¹ := by field_simp
          _ = (1 + v) * (-(((1 - v) * u)⁻¹)) := by rw [inv_neg]
          _ = -((1 + v) * ((1 - v) * u)⁻¹) := by ring
          _ = -((1 + v) / ((1 - v) * u)) := by rw [div_eq_mul_inv]
      rw [h]
    _ = - edToMontY a d u v := rfl

theorem montToEdU_neg {K : Type*} [Field K] (x y : K) :
    montToEdU x (-y) = - montToEdU x y := by
  calc
    montToEdU x (-y) = x / (-y) := rfl
    _ = -(x / y) := by rw [div_neg x y]
    _ = - montToEdU x y := rfl

theorem montA_sq_sub_four {K : Type*} [Field K] {a d : K} (h : a - d ≠ 0) :
    (montA a d) ^ 2 - 4 = 16 * a * d / (a - d) ^ 2 := by
  have h₂ : (a - d : K) * (a - d : K) ≠ 0 := mul_ne_zero h h
  calc
    (montA a d) ^ 2 - 4 = (2 * (a + d) / (a - d)) ^ 2 - 4 := rfl
    _ = 16 * a * d / (a - d) ^ 2 := by
      field_simp [h, h₂]
      <;> ring
      <;> field_simp [h, h₂]
      <;> ring

theorem montB_times_montA_sq_sub_four {K : Type*} [Field K] {a d : K} (h : a - d ≠ 0) :
    montB a d * ((montA a d) ^ 2 - 4) = 64 * a * d / (a - d) ^ 3 := by
  have h₂ : (a - d : K) * (a - d : K) ≠ 0 := mul_ne_zero h h
  have h₃ : (a - d : K) * (a - d : K) * (a - d : K) ≠ 0 := mul_ne_zero h₂ h
  calc
    montB a d * ((montA a d) ^ 2 - 4) = (4 / (a - d)) * ((2 * (a + d) / (a - d)) ^ 2 - 4) := rfl
    _ = 64 * a * d / (a - d) ^ 3 := by
      field_simp [h, h₂, h₃]
      <;> ring
      <;> field_simp [h, h₂, h₃]
      <;> ring

theorem h3_proof (K : Type*) [Field K] : H3 K := by
  unfold H3
  constructor
  · -- negation-equivariance on the twisted-Edwards side
    intro a d u v
    exact edToMontY_neg u v
  · constructor
    · -- negation-equivariance on the Montgomery side
      intro x y
      exact montToEdU_neg x y
    · constructor
      · -- exact discriminant correspondence (A² − 4)
        intro a d h
        exact montA_sq_sub_four h
      · -- exact discriminant correspondence (B·(A² − 4))
        intro a d h
        exact montB_times_montA_sq_sub_four h
