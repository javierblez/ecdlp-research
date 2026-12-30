import Mathlib

theorem trace_recurrence_n2 (p t : ℤ) :
    p^2 + 1 - (t^2 - 2 * p) = (p + 1 - t) * (p + 1 + t) := by
  ring_nf
  <;>
  simp_all [mul_comm, mul_assoc, mul_left_comm]
  <;>
  ring_nf at *
  <;>
  linarith

theorem trace_recurrence_n3 (p t : ℤ) :
    p^3 + 1 - (t^3 - 3 * p * t) = (p + 1 - t) * (p^2 - p + 1 + (p + 1) * t + t^2) := by
  ring_nf
  <;>
  simp_all [mul_comm, mul_assoc, mul_left_comm]
  <;>
  ring_nf at *
  <;>
  linarith

def base_order (p t : ℤ) : ℤ := p + 1 - t

def ext_order_n2 (p t : ℤ) : ℤ := p^2 + 1 - (t^2 - 2 * p)

def ext_order_n3 (p t : ℤ) : ℤ := p^3 + 1 - (t^3 - 3 * p * t)

def cofactor_n2 (p t : ℤ) : ℤ := p + 1 + t

def cofactor_n3 (p t : ℤ) : ℤ := p^2 - p + 1 + (p + 1) * t + t^2

theorem divisibility_n2 (p t : ℤ) :
    ext_order_n2 p t = base_order p t * cofactor_n2 p t := by
  simp only [ext_order_n2, base_order, cofactor_n2]
  rw [trace_recurrence_n2]
  <;> ring_nf
  <;> simp_all [mul_comm, mul_assoc, mul_left_comm]
  <;> linarith

theorem divisibility_n3 (p t : ℤ) :
    ext_order_n3 p t = base_order p t * cofactor_n3 p t := by
  simp only [ext_order_n3, base_order, cofactor_n3]
  rw [trace_recurrence_n3]
  <;> ring_nf
  <;> simp_all [mul_comm, mul_assoc, mul_left_comm]
  <;> linarith

theorem cofactor_n2_growth (p t : ℤ) :
    cofactor_n2 p t = p + 1 + t := by
  simp [cofactor_n2]
  <;> ring_nf

theorem cofactor_n3_growth (p t : ℤ) :
    cofactor_n3 p t = p^2 - p + 1 + (p + 1) * t + t^2 := by
  simp [cofactor_n3]
  <;> ring_nf