import Mathlib.Algebra.Group.Defs
import Mathlib.Algebra.Group.Int.Defs
import Mathlib.Tactic.Abel

namespace B11E_1

/-- KZG (ASIACRYPT 2010) single-point opening completeness over any `AddCommGroup G`:
    from the polynomial remainder identity `p(τ) - y = q(τ) * (τ - z)`, commitment `C = p(τ)•P`
    and witness `W = q(τ)•P` satisfy `C - y•P = (τ - z)•W`. -/
theorem kzg_opening_completeness {G : Type*} [AddCommGroup G]
    (P C W : G) (p_tau q_tau y tau z : ℤ)
    (hC : C = p_tau • P) (hW : W = q_tau • P)
    (hdiv : p_tau - y = q_tau * (tau - z)) :
    C - y • P = (tau - z) • W := by
  rw [hC, hW, ← mul_zsmul, Int.mul_comm (tau - z) q_tau, ← hdiv, sub_zsmul]
  abel

/-- KZG evaluation-binding extraction: two openings `(y1, W1)` and `(y2, W2)` of the same
    commitment `C` at the same evaluation point `z` yield `(y2 - y1) • P = (tau - z) • (W1 - W2)`
    (solving `q`-SDH for `1/(τ - z) • P` whenever `y1 ≠ y2`). -/
theorem kzg_evaluation_binding {G : Type*} [AddCommGroup G]
    (P C W1 W2 : G) (y1 y2 tau z : ℤ)
    (h1 : C - y1 • P = (tau - z) • W1)
    (h2 : C - y2 • P = (tau - z) • W2) :
    (y2 - y1) • P = (tau - z) • (W1 - W2) := by
  calc (y2 - y1) • P = y2 • P - y1 • P := by rw [sub_zsmul]; abel
    _ = (C - y1 • P) - (C - y2 • P) := by abel
    _ = (tau - z) • W1 - (tau - z) • W2 := by rw [h1, h2]
    _ = (tau - z) • (W1 - W2) := by rw [zsmul_sub]

end B11E_1
