import Mathlib.Tactic

/-!
# Double-Base Number System (DBNS `{2^a * 3^b}`) Scalar-Multiplication Algebra (D-03)

Original Lean 4 + Mathlib formalization of the exact algebraic identities of
Dimitrov-Imbert-Mishra (2005) Double-Base Number Systems (DBNS) using mixed
doublings `[2]` and triplings `[3]` for elliptic-curve scalar multiplication (`T-0001`):

1. `dbns_term_step`: Horner evaluation of mixed `(dbl, tpl, add)` steps preserves
   `((2^a * 3^b) • acc) + s • P` identically!
2. `dbns_comm_dbl_tpl`: doubling and tripling commute unconditionally:
   `2 • (3 • P) = 3 • (2 • P) = 6 • P`.
3. `dbns_factor_2_3`: every term `2^a * 3^b` satisfies `2^a * 3^b * 2^c * 3^d = 2^(a+c) * 3^(b+d)`
   (allowing factorization of common `(2, 3)` powers in Horner DBNS chains!).
4. `dbns_neg_closure`: negating any signed term `±(2^a * 3^b)` flips sign at zero cost
   since `(-(2^a * 3^b)) • P = (2^a * 3^b) • (-P)`.
5. `dbns_tripling_saves_ops`: whenever a tripling `[3]P` costs strictly less than
   `dbl + add` (`T < D + A`), evaluating `3^b • P` via `b` triplings strictly beats
   `b` double-and-adds!
6. `dbns_6_power_step`: one `2 * 3` step saves over two sequential doublings plus
   one addition whenever `D + T < 2*D + A` (i.e., `T < D + A`).
-/

namespace DoubleBaseChain

/-- **1. Exact Horner mixed `(2^da * 3^db)` evaluation step**. -/
theorem dbns_term_step {G : Type*} [AddCommGroup G] (P : G)
    (acc s : ℤ) (da db : ℕ) :
    ((2 : ℤ) ^ da * (3 : ℤ) ^ db) • (acc • P) + s • P =
      ((2 : ℤ) ^ da * (3 : ℤ) ^ db * acc + s) • P := by
  rw [smul_smul, ← add_smul]

/-- **2. Commutativity of doubling and tripling**: `2•(3•P) = 3•(2•P) = 6•P`. -/
theorem dbns_comm_dbl_tpl {G : Type*} [AddCommGroup G] (P : G) :
    2 • (3 • P) = 3 • (2 • P) ∧ 2 • (3 • P) = 6 • P := by
  constructor
  · rw [smul_smul, smul_smul, mul_comm]
  · rw [smul_smul]; norm_num

/-- **3. Exact `(2, 3)`-power factorization law** for Horner DBNS chains. -/
theorem dbns_factor_2_3 (a b c d : ℕ) :
    (2 ^ a * 3 ^ b) * (2 ^ c * 3 ^ d) = 2 ^ (a + c) * 3 ^ (b + d) := by
  rw [pow_add, pow_add]; ring

/-- **4. Zero-cost negation of signed DBNS terms**. -/
theorem dbns_neg_closure {G : Type*} [AddCommGroup G] (P : G) (a b : ℕ) :
    (-((2 : ℤ) ^ a * (3 : ℤ) ^ b)) • P = ((2 : ℤ) ^ a * (3 : ℤ) ^ b) • (-P) := by
  rw [smul_neg, neg_smul]

/-- **5. Pure tripling chain strictly beats double-and-add** when `T < D + A`. -/
theorem dbns_tripling_saves_ops {b T D A : ℝ} (hb : 0 < b) (h : T < D + A) :
    b * T < b * (D + A) :=
  mul_lt_mul_of_pos_left h hb

/-- **6. Mixed radix-6 step bound**: `D + T < 2*D + A ↔ T < D + A`. -/
theorem dbns_6_power_step (T D A : ℝ) :
    D + T < 2 * D + A ↔ T < D + A := by
  constructor <;> intro h <;> linarith

end DoubleBaseChain