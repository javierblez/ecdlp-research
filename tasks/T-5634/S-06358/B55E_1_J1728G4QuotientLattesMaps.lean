import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B55E_1

def L1pi {F : Type*} [Field F] (a t : F) : F :=
  -(t + a) ^ 2 / (4 * t)

def L2 {F : Type*} [Field F] (a t : F) : F :=
  (t - a) ^ 4 / (16 * t * (t + a) ^ 2)

def L3 {F : Type*} [Field F] (a t : F) : F :=
  t * (t ^ 4 - 12 * a * t ^ 3 + 30 * a ^ 2 * t ^ 2 + 36 * a ^ 3 * t + 9 * a ^ 4) ^ 2 /
    (3 * t ^ 2 + 6 * a * t - a ^ 2) ^ 4

/-- `j = 1728` `G_4`-Quotient (`t = x^2`) Lattès Maps `L_{1+i}`, `L_2`, `L_3` over ANY `Field F`:
    Exact Square `L_{1+i}^2 = L_2`, Degree-18 Commutation `L_{1+i} ∘ L_3 = L_3 ∘ L_{1+i}` & Scale Equivariance. -/
theorem j1728_g4_quotient_lattes_maps {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) :
    (∀ a t : F, t ≠ 0 → t + a ≠ 0 → L1pi a (L1pi a t) = L2 a t) ∧
    (∀ a t : F, t ≠ 0 →
      3 * t ^ 2 + 6 * a * t - a ^ 2 ≠ 0 →
      t ^ 4 - 12 * a * t ^ 3 + 30 * a ^ 2 * t ^ 2 + 36 * a ^ 3 * t + 9 * a ^ 4 ≠ 0 →
      L1pi a (L3 a t) = L3 a (L1pi a t)) ∧
    (∀ a t c : F, c ≠ 0 →
      L1pi (c * a) (c * t) = c * L1pi a t ∧
      L2 (c * a) (c * t) = c * L2 a t ∧
      L3 (c * a) (c * t) = c * L3 a t) := by
  have h4 : (4 : F) ≠ 0 := by
    rw [show (4 : F) = 2 * 2 by ring]; exact mul_ne_zero h2 h2
  have h16 : (16 : F) ≠ 0 := by
    rw [show (16 : F) = 4 * 4 by ring]; exact mul_ne_zero h4 h4
  have h256 : (256 : F) ≠ 0 := by
    rw [show (256 : F) = 16 * 16 by ring]; exact mul_ne_zero h16 h16
  refine ⟨?_, ?_, ?_⟩
  · intro a t ht hta
    unfold L1pi L2
    have hnum : -(t + a) ^ 2 / (4 * t) + a = -(t - a) ^ 2 / (4 * t) := by
      field_simp [h4, ht]; ring
    rw [hnum]; field_simp [h4, h16, ht, hta]; ring
  · intro a t ht hd3 hn3
    unfold L1pi L3
    set N3 := t ^ 4 - 12 * a * t ^ 3 + 30 * a ^ 2 * t ^ 2 + 36 * a ^ 3 * t + 9 * a ^ 4
    set D3 := 3 * t ^ 2 + 6 * a * t - a ^ 2
    set D3c := 3 * t ^ 4 - 12 * a * t ^ 3 - 46 * a ^ 2 * t ^ 2 - 12 * a ^ 3 * t + 3 * a ^ 4
    set Q8 := t ^ 8 + 56 * a * t ^ 7 + 796 * a ^ 2 * t ^ 6 + 392 * a ^ 3 * t ^ 5 +
              1606 * a ^ 4 * t ^ 4 + 392 * a ^ 5 * t ^ 3 + 796 * a ^ 6 * t ^ 2 + 56 * a ^ 7 * t + a ^ 8
    have hd3c_sq : D3c ^ 2 = N3 * D3 ^ 2 := by dsimp only [D3c, N3, D3]; ring
    have hd3c : D3c ≠ 0 := by
      intro h0
      have hprod : N3 * (D3 * D3) = 0 := by
        calc N3 * (D3 * D3) = N3 * D3 ^ 2 := by ring
          _ = D3c ^ 2 := hd3c_sq.symm
          _ = 0 := by rw [h0]; ring
      rcases mul_eq_zero.mp hprod with hN | hD2
      · exact hn3 hN
      · rcases mul_eq_zero.mp hD2 with hD | hD <;> exact hd3 hD
    have hden_rhs : 3 * (-(t + a) ^ 2 / (4 * t)) ^ 2 + 6 * a * (-(t + a) ^ 2 / (4 * t)) - a ^ 2 =
        D3c / (16 * t ^ 2) := by
      field_simp [h4, h16, ht]; dsimp only [D3c]; ring
    have hnum_lhs : t * N3 ^ 2 / D3 ^ 4 + a = (t + a) * Q8 / D3 ^ 4 := by
      field_simp [hd3]; dsimp only [N3, D3, Q8]; ring
    have hnum_rhs : (-(t + a) ^ 2 / (4 * t)) ^ 4 - 12 * a * (-(t + a) ^ 2 / (4 * t)) ^ 3 +
        30 * a ^ 2 * (-(t + a) ^ 2 / (4 * t)) ^ 2 + 36 * a ^ 3 * (-(t + a) ^ 2 / (4 * t)) + 9 * a ^ 4 =
        Q8 / (256 * t ^ 4) := by
      field_simp [h4, h16, h256, ht]; dsimp only [Q8]; ring
    have hd3c4 : D3c ^ 4 = N3 ^ 2 * D3 ^ 4 := by
      calc D3c ^ 4 = (D3c ^ 2) ^ 2 := by ring
        _ = (N3 * D3 ^ 2) ^ 2 := by rw [hd3c_sq]
        _ = N3 ^ 2 * D3 ^ 4 := by ring
    rw [hnum_lhs, hden_rhs, hnum_rhs]
    field_simp [h4, h16, h256, ht, hd3, hn3, hd3c]
    rw [hd3c4]; ring
  · intro a t c hc
    unfold L1pi L2 L3
    refine ⟨?_, ?_, ?_⟩
    · field_simp [hc]
    · field_simp [hc]
    · field_simp [hc]

end B55E_1
