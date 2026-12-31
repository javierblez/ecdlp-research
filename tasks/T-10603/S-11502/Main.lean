import Mathlib
import Mathlib.Tactic

-- Sextic-twist Frobenius trace conservation for the j = 0 CM curve family
-- E_b / F_p : y^2 = x^3 + b.
--
-- For p = a^2 - a*c + c^2 the six sextic-twist Frobenius traces are
--   t_0 = 2a - c,  t_1 = a + c,  t_2 = -a + 2c,  t_{i+3} = -t_i.
--
-- This file proves ECDLP.R1013.H1 with zero `sorry` and zero custom axioms:
--   sum t_i = 0,  sum t_i^2 = 12 p,  sum (p+1-t_i) = 6(p+1).
--
-- These are pure integer-algebra identities; the third follows from the first.
-- Geometrically, N_i = p+1-t_i is the group order of the i-th sextic twist, so
-- sum N_i = 6(p+1) is conservation of the total number of points across the six
-- sextic twists. It says nothing about the hardness of one ECDLP instance: each
-- twist individually still has generic-group complexity Omega(sqrt(r)), and
-- knowing the sum of six unrelated group orders yields no algorithm to compute
-- n = log_P(Q) on a fixed curve faster than Omega(sqrt(r)).

namespace ECDLP.R1013

def t (i : ℕ) (a c : ℤ) : ℤ :=
  match i with
  | 0 => 2 * a - c
  | 1 => a + c
  | 2 => -a + 2 * c
  | 3 => -(2 * a - c)
  | 4 => -(a + c)
  | _ => -(-a + 2 * c)

theorem H1 (a c p : ℤ) (hp : p = a * a - a * c + c * c) :
  (Finset.sum (Finset.range 6) (fun i => t i a c)) = 0 ∧
  (Finset.sum (Finset.range 6) (fun i => (t i a c) ^ 2)) = 12 * p ∧
  (Finset.sum (Finset.range 6) (fun i => (p + 1 - t i a c))) = 6 * (p + 1) := by
  have h_sum : (Finset.sum (Finset.range 6) (fun i => t i a c)) = 0 := by
    simp [t, Finset.sum_range_succ]
    <;> ring_nf at *
    <;> norm_num at *
    <;> linarith

  have h_sq : (Finset.sum (Finset.range 6) (fun i => (t i a c) ^ 2)) = 12 * p := by
    have h₁ : (Finset.sum (Finset.range 6) (fun i => (t i a c) ^ 2)) = 12 * (a * a - a * c + c * c) := by
      simp [t, Finset.sum_range_succ, pow_two, mul_assoc]
      <;> ring_nf at *
      <;> norm_num at *
      <;> linarith
    calc
      (Finset.sum (Finset.range 6) (fun i => (t i a c) ^ 2)) = 12 * (a * a - a * c + c * c) := by rw [h₁]
      _ = 12 * p := by rw [hp]

  have h_order : (Finset.sum (Finset.range 6) (fun i => (p + 1 - t i a c))) = 6 * (p + 1) := by
    calc
      (Finset.sum (Finset.range 6) (fun i => (p + 1 - t i a c))) =
          6 * (p + 1) - (Finset.sum (Finset.range 6) (fun i => t i a c)) := by
        simp [t, Finset.sum_range_succ, Finset.sum_sub_distrib, Finset.sum_const,
          nsmul_eq_mul]
        <;> ring_nf at *
        <;> norm_num at *
        <;> linarith
      _ = 6 * (p + 1) - 0 := by rw [h_sum]
      _ = 6 * (p + 1) := by ring_nf

  exact ⟨h_sum, h_sq, h_order⟩
