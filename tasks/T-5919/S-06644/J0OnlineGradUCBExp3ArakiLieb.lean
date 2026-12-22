import Mathlib.Tactic

/-!
# Online Gradient Descent, UCB, EXP3, Araki-Lieb, and Core Allocation

Five online-learning, quantum-entropy, and cooperative-game theorems:
1. Online gradient descent one-step potential decrease identity.
2. UCB1 confidence bonus monotonicity in total rounds and inverse count.
3. EXP3 unbiased importance-weighted reward estimator identity.
4. Araki-Lieb entropy triangle inequality |S_A - S_B| <= S_AB <= S_A + S_B.
5. Cooperative game core allocation efficiency and coalitional rationality check.
-/

namespace J0OnlineGradUCBExp3ArakiLieb

/-- Online gradient descent step satisfies ||x' - x*||^2 = ||x - x*||^2 - 2*eta*g*(x-x*) + eta^2*g^2. -/
theorem ogd_potential_step {K : Type*} [Field K] [CharZero K]
    (x xstar g eta : K) :
    let xnext := x - eta * g
    (xnext - xstar) ^ 2 = (x - xstar) ^ 2 - 2 * eta * g * (x - xstar) + eta ^ 2 * g ^ 2 ∧
    eta * (g * (x - xstar)) = ((x - xstar) ^ 2 - (xnext - xstar) ^ 2 + eta ^ 2 * g ^ 2) / 2 := by
  dsimp only
  constructor <;> ring

/-- UCB exploration radius c/sqrt(n) strictly shrinks as pull count n grows. -/
theorem ucb_radius_sq_decreasing {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (c t n1 n2 : K)
    (hc : 0 < c) (ht : 0 < t) (hn1 : 0 < n1) (hlt : n1 < n2) :
    c * t / n2 < c * t / n1 := by
  exact div_lt_div_of_pos_left (mul_pos hc ht) hn1 hlt

/-- EXP3 importance-weighted estimator satisfies E[r_hat] = r across positive arm probability p. -/
theorem exp3_unbiased_estimator {K : Type*} [Field K]
    (p r : K) (hp : p ≠ 0) :
    p * (r / p) + (1 - p) * 0 = r := by
  field_simp [hp]
  ring

/-- Araki-Lieb triangle inequality from subadditivity and purification S_AC = S_B, S_BC = S_A. -/
theorem araki_lieb_triangle {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (SA SB SAB : K)
    (hsub : SAB ≤ SA + SB)
    (hpur1 : SA ≤ SB + SAB)
    (hpur2 : SB ≤ SA + SAB) :
    |SA - SB| ≤ SAB ∧ SAB ≤ SA + SB := by
  refine ⟨abs_le.mpr ⟨by linarith, by linarith⟩, hsub⟩

/-- A two-player core allocation (x1, x2) satisfies x1+x2 = v12, x1>=v1, x2>=v2 iff v1+v2<=v12. -/
theorem two_player_core_nonempty_iff {K : Type*} [Field K] [LinearOrder K]
    [IsStrictOrderedRing K] (v1 v2 v12 : K) :
    (∃ x1 x2 : K, x1 + x2 = v12 ∧ v1 ≤ x1 ∧ v2 ≤ x2) ↔ v1 + v2 ≤ v12 := by
  constructor
  · rintro ⟨x1, x2, hsum, h1, h2⟩; linarith
  · intro h
    exact ⟨v1, v12 - v1, by ring, le_rfl, by linarith⟩

end J0OnlineGradUCBExp3ArakiLieb
