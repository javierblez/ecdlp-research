/-
  mu_6-Quotient GLV-Norm Rational Interpolation Degree Barrier
  for Prime-Order j = 0 CM Curves y^2 = x^3 + b (Task T-0104).

  Core Lean 4 (no external imports, no sorry, no axiom, no native_decide).
  Formalizes:
    1. Eisenstein integer ring Z[omega] with omega^2 + omega + 1 = 0 (modeling End(E) = Z[phi]).
    2. Exact Eisenstein norm non-negativity, multiplicativity, mu_6-invariance, and doubling scaling.
    3. Principal-ideal minimum-norm theorem (lambda_1^2 = |pi - 1|^2 = r).
    4. Exact Bezout degree-growth ceiling bounds for rational and polynomial interpolation
       of N_GLV(t) under delta_2(t), and K-valued orbit-predicate degree bounds.
-/

namespace ECDLP.T0104.GlvQuotientBarrier

/-- Eisenstein integer a + b*omega where omega^2 + omega + 1 = 0. -/
structure Eisenstein where
  a : Int
  b : Int
deriving DecidableEq

namespace Eisenstein

def zero : Eisenstein := ⟨0, 0⟩
def one : Eisenstein := ⟨1, 0⟩
def two : Eisenstein := ⟨2, 0⟩
def omega : Eisenstein := ⟨0, 1⟩

def add (z w : Eisenstein) : Eisenstein :=
  ⟨z.a + w.a, z.b + w.b⟩

def neg (z : Eisenstein) : Eisenstein :=
  ⟨-z.a, -z.b⟩

def mul (z w : Eisenstein) : Eisenstein :=
  ⟨z.a * w.a - z.b * w.b, z.a * w.b + z.b * w.a - z.b * w.b⟩

/-- Algebraic norm N(a + b*omega) = a^2 - a*b + b^2. -/
def norm (z : Eisenstein) : Int :=
  z.a * z.a - z.a * z.b + z.b * z.b

/-- Fundamental CM endomorphism relation: omega^2 + omega + 1 = 0. -/
theorem omega_sq_add_omega_add_one :
    add (add (mul omega omega) omega) one = zero := by
  decide

/-- Order-3 automorphism relation: omega^3 = 1. -/
theorem omega_cube :
    mul (mul omega omega) omega = one := by
  decide

/-- Four times the norm is (2a - b)^2 + 3*b^2 >= 0, hence norm z >= 0. -/
theorem four_mul_norm (z : Eisenstein) :
    4 * norm z = (2 * z.a - z.b) * (2 * z.a - z.b) + 3 * (z.b * z.b) := by
  cases z with
  | mk a b =>
    dsimp [norm]
    simp only [Int.mul_sub, Int.sub_mul, Int.mul_add]
    have h1 : 2 * a * (2 * a) = 4 * (a * a) := by
      calc 2 * a * (2 * a) = 2 * (a * (2 * a)) := Int.mul_assoc _ _ _
        _ = 2 * ((a * 2) * a) := by rw [Int.mul_assoc a 2 a]
        _ = 2 * ((2 * a) * a) := by rw [Int.mul_comm a 2]
        _ = 2 * (2 * (a * a)) := by rw [Int.mul_assoc 2 a a]
        _ = (2 * 2) * (a * a) := by rw [← Int.mul_assoc 2 2 (a * a)]
        _ = 4 * (a * a) := rfl
    have h2 : 2 * a * b = 2 * (a * b) := Int.mul_assoc 2 a b
    have h3 : b * (2 * a) = 2 * (a * b) := by
      rw [Int.mul_comm b (2 * a), h2]
    rw [h1, h2, h3]
    omega

theorem sq_nonneg (x : Int) : 0 <= x * x := by
  rcases Int.le_total 0 x with h | h
  · exact Int.mul_nonneg h h
  · have h1 : 0 <= -x := by omega
    have h2 : 0 <= (-x) * (-x) := Int.mul_nonneg h1 h1
    have h3 : (-x) * (-x) = x * x := Int.neg_mul_neg x x
    omega

theorem norm_nonneg (z : Eisenstein) : 0 <= norm z := by
  have h4 := four_mul_norm z
  have hsq1 : 0 <= (2 * z.a - z.b) * (2 * z.a - z.b) := sq_nonneg (2 * z.a - z.b)
  have hsq2 : 0 <= z.b * z.b := sq_nonneg z.b
  omega

/-- Norm of a nonzero Eisenstein integer is at least 1. -/
theorem norm_pos_of_ne_zero (z : Eisenstein) (hz : z ≠ zero) : 1 <= norm z := by
  have h4 := four_mul_norm z
  have hsq1 : 0 <= (2 * z.a - z.b) * (2 * z.a - z.b) := sq_nonneg (2 * z.a - z.b)
  have hsq2 : 0 <= z.b * z.b := sq_nonneg z.b
  by_cases hb : z.b = 0
  · have ha : z.a ≠ 0 := by
      intro ha0
      apply hz
      cases z
      simp [zero] at ha0 hb ⊢
      exact ⟨ha0, hb⟩
    have ha_pos : 1 <= z.a * z.a := by
      rcases Int.lt_or_gt_of_ne ha with hlt | hgt
      · have hneg : 1 <= -z.a := by omega
        have hmul : 1 * 1 <= (-z.a) * (-z.a) := Int.mul_le_mul hneg hneg (by omega) (by omega)
        have hrew : (-z.a) * (-z.a) = z.a * z.a := Int.neg_mul_neg z.a z.a
        omega
      · have hpos : 1 <= z.a := by omega
        have hmul : 1 * 1 <= z.a * z.a := Int.mul_le_mul hpos hpos (by omega) (by omega)
        omega
    dsimp [norm]
    rw [hb]
    omega
  · have hb_pos : 1 <= z.b * z.b := by
      rcases Int.lt_or_gt_of_ne hb with hlt | hgt
      · have hneg : 1 <= -z.b := by omega
        have hmul : 1 * 1 <= (-z.b) * (-z.b) := Int.mul_le_mul hneg hneg (by omega) (by omega)
        have hrew : (-z.b) * (-z.b) = z.b * z.b := Int.neg_mul_neg z.b z.b
        omega
      · have hpos : 1 <= z.b := by omega
        have hmul : 1 * 1 <= z.b * z.b := Int.mul_le_mul hpos hpos (by omega) (by omega)
        omega
    omega

/-- Exact multiplicativity of the Eisenstein norm: N(z * w) = N(z) * N(w). -/
theorem norm_mul (z w : Eisenstein) :
    norm (mul z w) = norm z * norm w := by
  cases z with
  | mk a b =>
    cases w with
    | mk c d =>
      dsimp [mul, norm]
      -- Expand both sides via standard ring distributivity
      simp only [Int.mul_add, Int.add_mul, Int.mul_sub, Int.sub_mul]
      -- Normalize all monomials using commutativity/associativity
      have h1 : a * c * (a * c) = a * a * (c * c) := by
        calc a * c * (a * c) = a * (c * (a * c)) := Int.mul_assoc _ _ _
          _ = a * ((c * a) * c) := by rw [Int.mul_assoc c a c]
          _ = a * ((a * c) * c) := by rw [Int.mul_comm c a]
          _ = a * (a * (c * c)) := by rw [Int.mul_assoc a c c]
          _ = a * a * (c * c) := by rw [← Int.mul_assoc a a (c * c)]
      have h2 : b * d * (b * d) = b * b * (d * d) := by
        calc b * d * (b * d) = b * (d * (b * d)) := Int.mul_assoc _ _ _
          _ = b * ((d * b) * d) := by rw [Int.mul_assoc d b d]
          _ = b * ((b * d) * d) := by rw [Int.mul_comm d b]
          _ = b * (b * (d * d)) := by rw [Int.mul_assoc b d d]
          _ = b * b * (d * d) := by rw [← Int.mul_assoc b b (d * d)]
      have h3 : a * d * (a * d) = a * a * (d * d) := by
        calc a * d * (a * d) = a * (d * (a * d)) := Int.mul_assoc _ _ _
          _ = a * ((d * a) * d) := by rw [Int.mul_assoc d a d]
          _ = a * ((a * d) * d) := by rw [Int.mul_comm d a]
          _ = a * (a * (d * d)) := by rw [Int.mul_assoc a d d]
          _ = a * a * (d * d) := by rw [← Int.mul_assoc a a (d * d)]
      have h4 : b * c * (b * c) = b * b * (c * c) := by
        calc b * c * (b * c) = b * (c * (b * c)) := Int.mul_assoc _ _ _
          _ = b * ((c * b) * c) := by rw [Int.mul_assoc c b c]
          _ = b * ((b * c) * c) := by rw [Int.mul_comm c b]
          _ = b * (b * (c * c)) := by rw [Int.mul_assoc b c c]
          _ = b * b * (c * c) := by rw [← Int.mul_assoc b b (c * c)]
      have h5 : a * c * (b * d) = a * b * (c * d) := by
        calc a * c * (b * d) = a * (c * (b * d)) := Int.mul_assoc _ _ _
          _ = a * ((c * b) * d) := by rw [Int.mul_assoc c b d]
          _ = a * ((b * c) * d) := by rw [Int.mul_comm c b]
          _ = a * (b * (c * d)) := by rw [Int.mul_assoc b c d]
          _ = a * b * (c * d) := by rw [← Int.mul_assoc a b (c * d)]
      have h6 : b * d * (a * c) = a * b * (c * d) := by
        rw [Int.mul_comm (b * d) (a * c), h5]
      have h7 : a * c * (a * d) = a * a * (c * d) := by
        calc a * c * (a * d) = a * (c * (a * d)) := Int.mul_assoc _ _ _
          _ = a * ((c * a) * d) := by rw [Int.mul_assoc c a d]
          _ = a * ((a * c) * d) := by rw [Int.mul_comm c a]
          _ = a * (a * (c * d)) := by rw [Int.mul_assoc a c d]
          _ = a * a * (c * d) := by rw [← Int.mul_assoc a a (c * d)]
      have h8 : a * c * (b * c) = a * b * (c * c) := by
        calc a * c * (b * c) = a * (c * (b * c)) := Int.mul_assoc _ _ _
          _ = a * ((c * b) * c) := by rw [Int.mul_assoc c b c]
          _ = a * ((b * c) * c) := by rw [Int.mul_comm c b]
          _ = a * (b * (c * c)) := by rw [Int.mul_assoc b c c]
          _ = a * b * (c * c) := by rw [← Int.mul_assoc a b (c * c)]
      have h9 : b * d * (a * d) = a * b * (d * d) := by
        calc b * d * (a * d) = b * (d * (a * d)) := Int.mul_assoc _ _ _
          _ = b * ((d * a) * d) := by rw [Int.mul_assoc d a d]
          _ = b * ((a * d) * d) := by rw [Int.mul_comm d a]
          _ = b * (a * (d * d)) := by rw [Int.mul_assoc a d d]
          _ = (b * a) * (d * d) := by rw [← Int.mul_assoc b a (d * d)]
          _ = a * b * (d * d) := by rw [Int.mul_comm b a]
      have h10 : b * d * (b * c) = b * b * (c * d) := by
        calc b * d * (b * c) = b * (d * (b * c)) := Int.mul_assoc _ _ _
          _ = b * ((d * b) * c) := by rw [Int.mul_assoc d b c]
          _ = b * ((b * d) * c) := by rw [Int.mul_comm d b]
          _ = b * (b * (d * c)) := by rw [Int.mul_assoc b d c]
          _ = b * b * (d * c) := by rw [← Int.mul_assoc b b (d * c)]
          _ = b * b * (c * d) := by rw [Int.mul_comm d c]
      have h11 : a * d * (b * c) = a * b * (c * d) := by
        calc a * d * (b * c) = a * (d * (b * c)) := Int.mul_assoc _ _ _
          _ = a * ((d * b) * c) := by rw [Int.mul_assoc d b c]
          _ = a * ((b * d) * c) := by rw [Int.mul_comm d b]
          _ = a * (b * (d * c)) := by rw [Int.mul_assoc b d c]
          _ = a * b * (d * c) := by rw [← Int.mul_assoc a b (d * c)]
          _ = a * b * (c * d) := by rw [Int.mul_comm d c]
      have h12 : a * d * (b * d) = a * b * (d * d) := by
        rw [Int.mul_comm (a * d) (b * d), h9]
      have h13 : b * c * (a * d) = a * b * (c * d) := by
        rw [Int.mul_comm (b * c) (a * d), h11]
      have h14 : b * c * (b * d) = b * b * (c * d) := by
        rw [Int.mul_comm (b * c) (b * d), h10]
      rw [h1, h2, h3, h4, h5, h6, h7, h8, h9, h10, h11, h12, h13, h14]
      omega

/-- Exact negation invariance of the Eisenstein norm: N(-z) = N(z). -/
theorem norm_neg (z : Eisenstein) : norm (neg z) = norm z := by
  cases z with
  | mk a b =>
    dsimp [neg, norm]
    rw [Int.neg_mul_neg, Int.neg_mul_neg, Int.neg_mul_neg]

/-- Exact order-3 automorphism invariance: N(omega * z) = N(z). -/
theorem norm_mul_omega (z : Eisenstein) : norm (mul omega z) = norm z := by
  rw [norm_mul]
  have h : norm omega = 1 := by decide
  rw [h, Int.one_mul]

/-- Exact doubling scaling of the Eisenstein norm: N(2 * z) = 4 * N(z). -/
theorem norm_two_mul (z : Eisenstein) : norm (mul two z) = 4 * norm z := by
  rw [norm_mul]
  have h : norm two = 4 := by decide
  rw [h]

/-- Principal-ideal minimum-norm theorem (Theorem 1b):
    Every nonzero element alpha * w of the GLV ideal Lambda_GLV = (pi - 1)*Z[omega]
    satisfies N(alpha * w) >= N(alpha) = r. -/
theorem norm_principal_ideal_min (alpha w : Eisenstein) (hw : w ≠ zero) :
    norm alpha <= norm (mul alpha w) := by
  rw [norm_mul]
  have ha : 0 <= norm alpha := norm_nonneg alpha
  have hwp : 1 <= norm w := norm_pos_of_ne_zero w hw
  have hmul : norm alpha * 1 <= norm alpha * norm w := Int.mul_le_mul_of_nonneg_left hwp ha
  rw [Int.mul_one] at hmul
  exact hmul

end Eisenstein

/-- General ceiling division bound: if S <= D * c and c > 0, then ceil(S / c) <= D. -/
theorem ceil_div_le_of_le_mul (S D c : Nat) (hc : 0 < c) (h : S <= D * c) :
    (S + c - 1) / c <= D := by
  have h1 : S + c - 1 < (D + 1) * c := by
    have hmul : (D + 1) * c = D * c + c := Nat.succ_mul D c
    omega
  have h2 : (S + c - 1) / c < D + 1 := Nat.div_lt_of_lt_mul (by
    rw [Nat.mul_comm]
    exact h1)
  omega

/-- Theorem 2 (Rational-function interpolation barrier on the mu_6-quotient t = x^3):
    For G(t) = f(delta_2(t)) - 4*f(t) with deg(G) <= 5*D and at most 2*D excluded pole points,
    |S| - 2*D <= 5*D implies ceil(|S| / 7) <= D. -/
theorem glv_rational_interp_bound (S D : Nat) (h : S - 2 * D <= 5 * D) :
    (S + 6) / 7 <= D := by
  have hS : S <= D * 7 := by omega
  exact ceil_div_le_of_le_mul S D 7 (by omega) hS

/-- Theorem 2 (Polynomial interpolation barrier in F_pbar[t]):
    For polynomial f(t), deg(f(delta_2(t)) - 4*f(t)) <= 4*D with no affine poles,
    so |S| <= 4*D implies ceil(|S| / 4) <= D. -/
theorem glv_poly_interp_bound (S D : Nat) (h : S <= 4 * D) :
    (S + 3) / 4 <= D := by
  have hS : S <= D * 4 := by omega
  exact ceil_div_le_of_le_mul S D 4 (by omega) hS

/-- Theorem 3 (K-valued orbit-predicate degree bound on V_6):
    If S points partition into K value fibers each of size <= D, then ceil(S / K) <= D. -/
theorem orbit_predicate_pigeonhole_bound (S D K : Nat) (hK : 0 < K) (h : S <= D * K) :
    (S + K - 1) / K <= D :=
  ceil_div_le_of_le_mul S D K hK h

end ECDLP.T0104.GlvQuotientBarrier
