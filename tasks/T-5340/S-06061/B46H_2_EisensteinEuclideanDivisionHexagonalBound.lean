import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

namespace B46H_2

def eAdd (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 + w.1, z.2 + w.2)
def eSub (z w : ℤ × ℤ) : ℤ × ℤ := (z.1 - w.1, z.2 - w.2)
def eMul (z w : ℤ × ℤ) : ℤ × ℤ :=
  (z.1 * w.1 - z.2 * w.2, z.1 * w.2 + z.2 * w.1 - z.2 * w.2)
def eConj (z : ℤ × ℤ) : ℤ × ℤ := (z.1 - z.2, -z.2)
def eNorm (z : ℤ × ℤ) : ℤ := z.1 ^ 2 - z.1 * z.2 + z.2 ^ 2

/-- Eisenstein Ring `ℤ[ω]` Euclidean Division Algorithm with Exact `3/4` Hexagonal Covering-Radius
    Bound (`4 * N(r) ≤ 3 * N(β)` and `N(r) < N(β)`), Machine-Certifying `ℤ[ω]` as a Euclidean Domain. -/
theorem eisenstein_euclidean_division_hexagonal_bound :
    (∀ z : ℤ × ℤ, 0 ≤ eNorm z ∧ (eNorm z = 0 ↔ z = (0, 0)) ∧ eMul z (eConj z) = (eNorm z, 0)) ∧
    (∀ z w : ℤ × ℤ, eNorm (eMul z w) = eNorm z * eNorm w) ∧
    (∀ α β : ℤ × ℤ, β ≠ (0, 0) →
      ∃ q r : ℤ × ℤ, α = eAdd (eMul q β) r ∧ 4 * eNorm r ≤ 3 * eNorm β ∧ eNorm r < eNorm β) := by
  have hnorm_ge : ∀ z : ℤ × ℤ, 0 ≤ eNorm z := fun ⟨a, b⟩ => by
    unfold eNorm; dsimp only
    have h4 : 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 := by ring
    nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
  have hnorm_zero : ∀ z : ℤ × ℤ, eNorm z = 0 ↔ z = (0, 0) := fun ⟨a, b⟩ => by
    unfold eNorm; dsimp only
    constructor
    · intro h
      have h4 : (2 * a - b) ^ 2 + 3 * b ^ 2 = 0 := by linarith [show 4 * (a ^ 2 - a * b + b ^ 2) = (2 * a - b) ^ 2 + 3 * b ^ 2 by ring]
      have hb : b = 0 := by nlinarith [sq_nonneg (2 * a - b), sq_nonneg b]
      have ha : a = 0 := by nlinarith [sq_nonneg (2 * a - b)]
      exact Prod.ext ha hb
    · intro h; rcases Prod.mk.inj h with ⟨rfl, rfl⟩; ring
  have hmul : ∀ z w : ℤ × ℤ, eNorm (eMul z w) = eNorm z * eNorm w := fun ⟨a, b⟩ ⟨c, d⟩ => by
    unfold eNorm eMul; dsimp only; ring
  refine ⟨fun z => ⟨hnorm_ge z, hnorm_zero z, by unfold eMul eConj eNorm; apply Prod.ext <;> ring⟩, hmul, ?_⟩
  intro ⟨a, b⟩ ⟨c, d⟩ hβ
  set N := eNorm (c, d)
  have hNpos : 0 < N := by
    have hge := hnorm_ge (c, d)
    have hne : N ≠ 0 := fun h0 => hβ ((hnorm_zero (c, d)).mp h0)
    omega
  set x := a * c - a * d + b * d
  set y := b * c - a * d
  set q1 := (2 * x + N) / (2 * N)
  set q2 := (2 * y + N) / (2 * N)
  set q : ℤ × ℤ := (q1, q2)
  set r : ℤ × ℤ := eSub (a, b) (eMul q (c, d))
  have h2Npos : 0 < 2 * N := by omega
  have hu_bounds : -N ≤ 2 * (x - N * q1) ∧ 2 * (x - N * q1) ≤ N := by
    have hdiv : 2 * x + N = (2 * N) * q1 + (2 * x + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * x + N) (2 * N)).symm
    have hrem0 : 0 ≤ (2 * x + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have hrem1 : (2 * x + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  have hv_bounds : -N ≤ 2 * (y - N * q2) ∧ 2 * (y - N * q2) ≤ N := by
    have hdiv : 2 * y + N = (2 * N) * q2 + (2 * y + N) % (2 * N) :=
      (Int.mul_ediv_add_emod (2 * y + N) (2 * N)).symm
    have hrem0 : 0 ≤ (2 * y + N) % (2 * N) := Int.emod_nonneg _ (by omega)
    have hrem1 : (2 * y + N) % (2 * N) < 2 * N := Int.emod_lt_of_pos _ h2Npos
    constructor <;> linarith
  set u := x - N * q1
  set v := y - N * q2
  have hprod_eq : eMul r (eConj (c, d)) = (u, v) := by
    unfold r eSub eMul eConj; dsimp only [u, v, x, y, q, N, eNorm]
    apply Prod.ext <;> ring
  have hnrN : eNorm r * N = eNorm (u, v) := by
    have hconjN : eNorm (eConj (c, d)) = N := by unfold eNorm eConj; dsimp only [N, eNorm]; ring
    calc eNorm r * N = eNorm r * eNorm (eConj (c, d)) := by rw [hconjN]
      _ = eNorm (eMul r (eConj (c, d))) := (hmul r (eConj (c, d))).symm
      _ = eNorm (u, v) := by rw [hprod_eq]
  have h4uv : 4 * eNorm (u, v) ≤ 3 * N ^ 2 := by
    unfold eNorm; dsimp only
    have hu2 : (2 * u) ^ 2 ≤ N ^ 2 := by nlinarith [hu_bounds.1, hu_bounds.2]
    have hv2 : (2 * v) ^ 2 ≤ N ^ 2 := by nlinarith [hv_bounds.1, hv_bounds.2]
    have huv : -(N ^ 2) ≤ (2 * u) * (2 * v) ∧ (2 * u) * (2 * v) ≤ N ^ 2 := by
      constructor
      · nlinarith [hu_bounds.1, hu_bounds.2, hv_bounds.1, hv_bounds.2]
      · nlinarith [hu_bounds.1, hu_bounds.2, hv_bounds.1, hv_bounds.2]
    have h4 : 4 * (u ^ 2 - u * v + v ^ 2) = (2 * u) ^ 2 - (2 * u) * (2 * v) + (2 * v) ^ 2 := by ring
    linarith
  have hbound : 4 * eNorm r ≤ 3 * N := by
    have : 4 * eNorm r * N ≤ 3 * N * N := by
      calc 4 * eNorm r * N = 4 * (eNorm r * N) := by ring
        _ = 4 * eNorm (u, v) := by rw [hnrN]
        _ ≤ 3 * N ^ 2 := h4uv
        _ = 3 * N * N := by ring
    nlinarith
  refine ⟨q, r, ?_, hbound, by omega⟩
  unfold r eAdd eSub; dsimp only
  apply Prod.ext <;> ring

end B46H_2
