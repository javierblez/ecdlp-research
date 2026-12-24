import Mathlib.Analysis.SpecialFunctions.Sqrt
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Basic
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

/-!
# Real `E(F_p)` vs. Ideal Shoup GGM Pollard-Rho Invariants (`T-7875` / `R988`)

Machine-checks the algebraic bridge between Teske `r`-adding Pollard-rho walks
in a prime-order cyclic group (such as `E(F_p)`) and in Shoup's ideal Generic
Group Model oracle of identical prime order `r`:
1. Inductive Teske `r`-adding linear walk invariant `W_n = a_n • P + b_n • Q`.
2. Exact collision-predicate isomorphism between a cyclic prime-order group
   `⟨P⟩` and an injective Shoup GGM handle encoding `σ : ZMod r → α`.
3. Unique secret-scalar extraction mod `r` from any non-trivial walk collision.
4. Hasse-interval prime-order uniqueness (`r ∣ N ∧ N < 2 * r ∧ 0 < N → N = r`).
5. Exact square-root scaling identity for `√(π r / 2)`.
-/

namespace ECDLP.R988.CurveVsGGM

section GroupAndGGM

variable {G : Type*} [AddCommGroup G]

/-- One step of a Teske `r`-adding walk tracking `(W, a, b)` given jump `(J, ca, cb)`. -/
def teskeStep (W J : G) (a b ca cb : ℤ) : G × ℤ × ℤ :=
  (W + J, a + ca, b + cb)

/-- Inductive linear invariant for a sequence of Teske `r`-adding steps:
if `W₀ = a₀ • P + b₀ • Q` and every jump satisfies `J_i = ca_i • P + cb_i • Q`,
then after any finite list of jumps the walk point remains `a • P + b • Q`. -/
theorem teske_walk_invariant (P Q : G) :
    ∀ (jumps : List (G × ℤ × ℤ)) (W : G) (a b : ℤ),
      W = a • P + b • Q →
      (∀ t ∈ jumps, t.1 = t.2.1 • P + t.2.2 • Q) →
      let final := jumps.foldl
        (fun st t => teskeStep st.1 t.1 st.2.1 st.2.2 t.2.1 t.2.2) (W, a, b)
      final.1 = final.2.1 • P + final.2.2 • Q
  | [], W, a, b, hW, _ => hW
  | (J, ca, cb) :: rest, W, a, b, hW, hj => by
    dsimp only [List.foldl, teskeStep]
    have hJ : J = ca • P + cb • Q := hj (J, ca, cb) (List.mem_cons_self ..)
    have hnext : W + J = (a + ca) • P + (b + cb) • Q := by
      rw [hW, hJ, add_zsmul, add_zsmul]
      abel
    have hj' : ∀ t ∈ rest, t.1 = t.2.1 • P + t.2.2 • Q :=
      fun t ht => hj t (List.mem_cons_of_mem _ ht)
    exact teske_walk_invariant P Q rest (W + J) (a + ca) (b + cb) hnext hj'

/-- In any additive group with `addOrderOf P = r`, two integer multiples `m • P = n • P`
agree if and only if `(m : ZMod r) = (n : ZMod r)`. -/
theorem zsmul_eq_iff_zmod {r : ℕ} (P : G) (hord : addOrderOf P = r) (m n : ℤ) :
    m • P = n • P ↔ (m : ZMod r) = (n : ZMod r) := by
  constructor
  · intro h
    have hsub : (m - n) • P = 0 := by
      rw [sub_zsmul, h, add_neg_cancel]
    have hdvd : (r : ℤ) ∣ (m - n) := by
      rw [← hord]
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mpr hsub
    have hz : ((m - n : ℤ) : ZMod r) = 0 := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mpr hdvd
    push_cast at hz
    exact sub_eq_zero.mp hz
  · intro h
    have hz : ((m - n : ℤ) : ZMod r) = 0 := by
      push_cast
      exact sub_eq_zero.mpr h
    have hdvd : (r : ℤ) ∣ (m - n) := (ZMod.intCast_zmod_eq_zero_iff_dvd _ _).mp hz
    have hsub : (m - n) • P = 0 := by
      rw [← hord] at hdvd
      exact addOrderOf_dvd_iff_zsmul_eq_zero.mp hdvd
    rw [sub_zsmul, add_eq_zero_iff_eq_neg, neg_neg] at hsub
    exact hsub

/-- Exact collision-predicate isomorphism between a concrete cyclic group `⟨P⟩` of order `r`
and Shoup's ideal GGM oracle `σ : ZMod r → α` (`σ` injective): two linear combinations
collide in `G` if and only if their GGM handles collide. -/
theorem group_ggm_collision_iff {r : ℕ} {α : Type*}
    (P : G) (hord : addOrderOf P = r)
    (σ : ZMod r → α) (hσ : Function.Injective σ)
    (k a₁ b₁ a₂ b₂ : ℤ) :
    a₁ • P + b₁ • (k • P) = a₂ • P + b₂ • (k • P) ↔
      σ ((a₁ : ZMod r) + (b₁ : ZMod r) * (k : ZMod r)) =
        σ ((a₂ : ZMod r) + (b₂ : ZMod r) * (k : ZMod r)) := by
  have hlhs : a₁ • P + b₁ • (k • P) = (a₁ + b₁ * k) • P := by
    rw [add_zsmul, mul_zsmul]
  have hrhs : a₂ • P + b₂ • (k • P) = (a₂ + b₂ * k) • P := by
    rw [add_zsmul, mul_zsmul]
  rw [hlhs, hrhs, zsmul_eq_iff_zmod P hord, hσ.eq_iff]
  push_cast
  rfl

/-- Non-trivial Teske walk collision in a prime-order group `G` (`addOrderOf P = r`)
uniquely recovers the discrete logarithm `k mod r`. -/
theorem teske_collision_extract {r : ℕ} [Fact r.Prime]
    (P : G) (hord : addOrderOf P = r) (k a₁ b₁ a₂ b₂ : ℤ)
    (hcoll : a₁ • P + b₁ • (k • P) = a₂ • P + b₂ • (k • P))
    (hb : (b₁ : ZMod r) ≠ (b₂ : ZMod r)) :
    (k : ZMod r) = ((a₁ : ZMod r) - (a₂ : ZMod r)) * ((b₂ : ZMod r) - (b₁ : ZMod r))⁻¹ := by
  have hmod : (a₁ : ZMod r) + (b₁ : ZMod r) * (k : ZMod r) =
      (a₂ : ZMod r) + (b₂ : ZMod r) * (k : ZMod r) :=
    (group_ggm_collision_iff P hord id Function.injective_id k a₁ b₁ a₂ b₂).mp hcoll
  have hsub : ((b₂ : ZMod r) - (b₁ : ZMod r)) * (k : ZMod r) =
      (a₁ : ZMod r) - (a₂ : ZMod r) := by
    linear_combination -hmod
  have hne : (b₂ : ZMod r) - (b₁ : ZMod r) ≠ 0 := sub_ne_zero.mpr (Ne.symm hb)
  calc
    (k : ZMod r) = ((b₂ : ZMod r) - (b₁ : ZMod r))⁻¹ *
        (((b₂ : ZMod r) - (b₁ : ZMod r)) * (k : ZMod r)) := by
      rw [← mul_assoc, inv_mul_cancel₀ hne, one_mul]
    _ = ((b₂ : ZMod r) - (b₁ : ZMod r))⁻¹ * ((a₁ : ZMod r) - (a₂ : ZMod r)) := by rw [hsub]
    _ = ((a₁ : ZMod r) - (a₂ : ZMod r)) * ((b₂ : ZMod r) - (b₁ : ZMod r))⁻¹ := mul_comm _ _

end GroupAndGGM

/-- Hasse-interval prime-order certification lemma: if a positive group order `N` is
divisible by `r` and strictly less than `2 * r`, then `N = r`. -/
theorem hasse_order_unique (r N : ℕ) (hN_pos : 0 < N) (hdvd : r ∣ N) (hlt : N < 2 * r) :
    N = r := by
  rcases hdvd with ⟨k, rfl⟩
  have hk_pos : 0 < k := by
    by_contra h
    have hk0 : k = 0 := by omega
    subst hk0
    simp at hN_pos
  have hk_lt : k < 2 := by nlinarith
  have hk1 : k = 1 := by omega
  subst hk1
  ring

/-- Exact square-root scaling ratio of the birthday expectation `√(π r / 2)`. -/
theorem birthday_sqrt_scaling (r₁ r₂ : ℝ) (hr₁ : 0 < r₁) (hr₂ : 0 < r₂) :
    Real.sqrt (Real.pi * r₂ / 2) / Real.sqrt (Real.pi * r₁ / 2) = Real.sqrt (r₂ / r₁) := by
  have hpi : 0 < Real.pi := Real.pi_pos
  rw [← Real.sqrt_div (by positivity)]
  congr 1
  field_simp [ne_of_gt hpi, ne_of_gt hr₁]

end ECDLP.R988.CurveVsGGM
