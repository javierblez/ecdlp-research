import Mathlib.Tactic

namespace ECDLP.R408J0

def eisensteinNorm {R : Type*} [CommRing R] (a b : R) : R :=
  a ^ 2 - a * b + b ^ 2

def trace0 {R : Type*} [CommRing R] (a b : R) : R :=
  2 * a - b

def trace2 {R : Type*} [CommRing R] (a b : R) : R :=
  -a - b

def trace4 {R : Type*} [CommRing R] (a b : R) : R :=
  -a + 2 * b

theorem omega_mul_norm {R : Type*} [CommRing R] (a b : R) :
    eisensteinNorm (-b) (a - b) = eisensteinNorm a b := by
  unfold eisensteinNorm
  ring

theorem omega2_mul_norm {R : Type*} [CommRing R] (a b : R) :
    eisensteinNorm (b - a) (-a) = eisensteinNorm a b := by
  unfold eisensteinNorm
  ring

theorem trace2_eq_trace_omega {R : Type*} [CommRing R] (a b : R) :
    trace0 (-b) (a - b) = trace2 a b := by
  unfold trace0 trace2
  ring

theorem trace4_eq_trace_omega2 {R : Type*} [CommRing R] (a b : R) :
    trace0 (b - a) (-a) = trace4 a b := by
  unfold trace0 trace4
  ring

theorem cubic_trace_sum {R : Type*} [CommRing R] (a b : R) :
    trace0 a b + trace2 a b + trace4 a b = 0 := by
  unfold trace0 trace2 trace4
  ring

theorem cubic_trace_sq_sum {R : Type*} [CommRing R] (a b : R) :
    trace0 a b ^ 2 + trace2 a b ^ 2 + trace4 a b ^ 2 = 6 * eisensteinNorm a b := by
  unfold trace0 trace2 trace4 eisensteinNorm
  ring

theorem cubic_trace_elem2 {R : Type*} [CommRing R] (a b : R) :
    trace0 a b * trace2 a b + trace2 a b * trace4 a b + trace4 a b * trace0 a b =
      -3 * eisensteinNorm a b := by
  unfold trace0 trace2 trace4 eisensteinNorm
  ring

theorem cubic_trace_fourth_sum {R : Type*} [CommRing R] (a b : R) :
    trace0 a b ^ 4 + trace2 a b ^ 4 + trace4 a b ^ 4 = 18 * eisensteinNorm a b ^ 2 := by
  unfold trace0 trace2 trace4 eisensteinNorm
  ring

theorem cubic_trace_charpoly {R : Type*} [CommRing R] (a b X : R) :
    (X - trace0 a b) * (X - trace2 a b) * (X - trace4 a b) =
      X ^ 3 - 3 * eisensteinNorm a b * X - trace0 a b * trace2 a b * trace4 a b := by
  unfold trace0 trace2 trace4 eisensteinNorm
  ring

theorem cubic_order_sum {R : Type*} [CommRing R] (a b : R) :
    eisensteinNorm (a - 1) b + eisensteinNorm (-b - 1) (a - b) +
        eisensteinNorm (b - a - 1) (-a) =
      3 * (eisensteinNorm a b + 1) := by
  unfold eisensteinNorm
  ring

theorem quadratic_twist_orders {R : Type*} [CommRing R] (a b : R) :
    eisensteinNorm (a - 1) b = eisensteinNorm a b + 1 - trace0 a b ∧
    eisensteinNorm (-a - 1) (-b) = eisensteinNorm a b + 1 + trace0 a b := by
  unfold eisensteinNorm trace0
  constructor <;> ring

theorem four_norm_decomp {R : Type*} [CommRing R] (a b : R) :
    4 * eisensteinNorm a b = trace0 a b ^ 2 + 3 * b ^ 2 := by
  unfold eisensteinNorm trace0
  ring

theorem quadratic_twist_product {R : Type*} [CommRing R] (a b : R) :
    eisensteinNorm (a - 1) b * eisensteinNorm (-a - 1) (-b) =
      (eisensteinNorm a b + 1) ^ 2 - trace0 a b ^ 2 ∧
    (eisensteinNorm a b + 1) ^ 2 - trace0 a b ^ 2 =
      (eisensteinNorm a b - 1) ^ 2 + 3 * b ^ 2 := by
  unfold eisensteinNorm trace0
  constructor <;> ring

theorem all_three_quadratic_twist_products {R : Type*} [CommRing R] (a b : R) :
    eisensteinNorm (a - 1) b * eisensteinNorm (-a - 1) (-b) =
      (eisensteinNorm a b - 1) ^ 2 + 3 * b ^ 2 ∧
    eisensteinNorm (-b - 1) (a - b) * eisensteinNorm (b - 1) (b - a) =
      (eisensteinNorm a b - 1) ^ 2 + 3 * (a - b) ^ 2 ∧
    eisensteinNorm (b - a - 1) (-a) * eisensteinNorm (a - b - 1) a =
      (eisensteinNorm a b - 1) ^ 2 + 3 * a ^ 2 := by
  unfold eisensteinNorm
  refine ⟨by ring, by ring, by ring⟩

theorem quadratic_twist_product_sum {R : Type*} [CommRing R] (a b : R) :
    eisensteinNorm (a - 1) b * eisensteinNorm (-a - 1) (-b) +
      eisensteinNorm (-b - 1) (a - b) * eisensteinNorm (b - 1) (b - a) +
      eisensteinNorm (b - a - 1) (-a) * eisensteinNorm (a - b - 1) a =
      3 * (eisensteinNorm a b ^ 2 + 1) := by
  unfold eisensteinNorm
  ring

theorem quadratic_twist_product_lower_bound (a b : ℤ) :
    (eisensteinNorm a b - 1) ^ 2 ≤
      eisensteinNorm (a - 1) b * eisensteinNorm (-a - 1) (-b) := by
  have h := (quadratic_twist_product a b).1.trans (quadratic_twist_product a b).2
  rw [h]
  nlinarith [sq_nonneg b]

theorem hasse_bound_cubic_traces (a b : ℤ) :
    trace0 a b ^ 2 ≤ 4 * eisensteinNorm a b ∧
    trace2 a b ^ 2 ≤ 4 * eisensteinNorm a b ∧
    trace4 a b ^ 2 ≤ 4 * eisensteinNorm a b := by
  unfold trace0 trace2 trace4 eisensteinNorm
  refine ⟨?_, ?_, ?_⟩ <;> nlinarith [sq_nonneg a, sq_nonneg b, sq_nonneg (a - b)]

theorem H3 {R : Type*} [CommRing R] (a b p : R) (hp : eisensteinNorm a b = p) :
    trace0 a b + trace2 a b + trace4 a b = 0 ∧
    trace0 a b ^ 2 + trace2 a b ^ 2 + trace4 a b ^ 2 = 6 * p ∧
    trace0 a b * trace2 a b + trace2 a b * trace4 a b + trace4 a b * trace0 a b = -3 * p ∧
    eisensteinNorm (a - 1) b * eisensteinNorm (-a - 1) (-b) = (p + 1) ^ 2 - trace0 a b ^ 2 ∧
    (p + 1) ^ 2 - trace0 a b ^ 2 = (p - 1) ^ 2 + 3 * b ^ 2 := by
  subst hp
  exact ⟨cubic_trace_sum a b,
    cubic_trace_sq_sum a b,
    cubic_trace_elem2 a b,
    (quadratic_twist_product a b).1,
    (quadratic_twist_product a b).2⟩

end ECDLP.R408J0
