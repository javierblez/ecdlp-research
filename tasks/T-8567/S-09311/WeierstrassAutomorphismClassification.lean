import Mathlib.Tactic

/-!
# T-8567 (ECDLP.R374.H2): automorphism classification of short Weierstrass curves

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R374`.  Defines the scaling map `phi_u(x,y) = (u^2*x, u^3*y)` and
proves:
- over any integral domain, if `a != 0` and `b != 0`, scaling preservation
  `u^4*a=a`, `u^6*b=b` forces `u = 1 ∨ u = -1`;
- if `i^2 = -1`, then `i^4 = 1` and `phi_i` is an order-4 automorphism of
  `y^2 = x^3 + a*x` (with `phi_i^2 = negation` and `phi_i^4 = id`);
- if `ω^2 - ω + 1 = 0`, then `ω^6 = 1` and `phi_ω` is an order-6
  automorphism of `y^2 = x^3 + b` (with `phi_ω^3 = negation` and
  `phi_ω^6 = id`).
-/

namespace ECDLP.R374

/-- Scaling map `phi_u(x,y) = (u^2*x, u^3*y)` on short Weierstrass curves. -/
def phiU {R : Type*} [CommRing R] (u : R) (P : R × R) : R × R :=
  (u ^ 2 * P.1, u ^ 3 * P.2)

/-- `phi_u` after `phi_v` equals `phi_{uv}`. -/
theorem phiU_comp {R : Type*} [CommRing R] (u v : R) (P : R × R) :
    phiU u (phiU v P) = phiU (u * v) P := by
  apply Prod.ext <;> dsimp only [phiU] <;> ring

/-- `phi_1` is the identity map. -/
theorem phiU_one {R : Type*} [CommRing R] (P : R × R) :
    phiU 1 P = P := by
  apply Prod.ext <;> dsimp only [phiU] <;> ring

/-- `phi_{-1}` is point negation `(x,y) -> (x,-y)`. -/
theorem phiU_neg_one {R : Type*} [CommRing R] (P : R × R) :
    phiU (-1) P = (P.1, -P.2) := by
  apply Prod.ext <;> dsimp only [phiU] <;> ring

/-- Curve-preservation criterion for `phi_u`: if `u^4*a=a` and `u^6*b=b`,
then `phi_u` maps points of `E_{a,b}: y^2=x^3+a*x+b` to points on the same
curve. -/
theorem phiU_preserves {R : Type*} [CommRing R] (a b u : R)
    (h4 : u ^ 4 * a = a) (h6 : u ^ 6 * b = b) :
    ∀ x y : R, y ^ 2 = x ^ 3 + a * x + b →
      (phiU u (x, y)).2 ^ 2 =
        (phiU u (x, y)).1 ^ 3 + a * (phiU u (x, y)).1 + b := by
  intro x y hy
  dsimp only [phiU]
  calc
    (u ^ 3 * y) ^ 2 = u ^ 6 * y ^ 2 := by ring
    _ = u ^ 6 * (x ^ 3 + a * x + b) := by rw [hy]
    _ = (u ^ 2 * x) ^ 3 + a * (u ^ 2 * x) + b := by
      linear_combination (u ^ 2 * x) * h4 + h6

/-- Over an integral domain, a nonzero `a` and nonzero `b` force every
scaling automorphism (`u^4*a=a`, `u^6*b=b`) to satisfy `u = 1` or
`u = -1` (so the scaling automorphism group has order 2). -/
theorem generic_aut_trichotomy {R : Type*} [CommRing R] [IsDomain R]
    (a b u : R) (ha : a ≠ 0) (hb : b ≠ 0)
    (h4 : u ^ 4 * a = a) (h6 : u ^ 6 * b = b) :
    u = 1 ∨ u = -1 := by
  have hu4 : u ^ 4 = 1 := by
    have h : a * u ^ 4 = a * 1 := by
      rw [mul_one, mul_comm, h4]
    exact mul_left_cancel₀ ha h
  have hu6 : u ^ 6 = 1 := by
    have h : b * u ^ 6 = b * 1 := by
      rw [mul_one, mul_comm, h6]
    exact mul_left_cancel₀ hb h
  have hu2 : u ^ 2 = 1 := by
    have h : u ^ 6 = u ^ 4 * u ^ 2 := by ring
    rw [hu6, hu4] at h
    simpa using h.symm
  have hfac : (u - 1) * (u + 1) = 0 := by
    linear_combination hu2
  rcases mul_eq_zero.mp hfac with hminus | hplus
  · left
    exact sub_eq_zero.mp hminus
  · right
    linear_combination hplus

/-- For `i^2 = -1`, the scaling map `phi_i` is an order-4 automorphism of
`y^2 = x^3 + a*x` (`j = 1728`): `i^4 = 1`, `phi_i` preserves the curve,
`phi_i^2` is negation, and `phi_i^4 = id`. -/
theorem j1728_automorphism_order_four {R : Type*} [CommRing R]
    (a i : R) (hi : i ^ 2 = -1) :
    i ^ 4 = 1 ∧
    (∀ x y : R, y ^ 2 = x ^ 3 + a * x + 0 →
      (phiU i (x, y)).2 ^ 2 =
        (phiU i (x, y)).1 ^ 3 + a * (phiU i (x, y)).1 + 0) ∧
    (∀ P : R × R, phiU i (phiU i P) = (P.1, -P.2)) ∧
    (∀ P : R × R, phiU i (phiU i (phiU i (phiU i P))) = P) := by
  have hi4 : i ^ 4 = 1 := by
    calc
      i ^ 4 = (i ^ 2) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hi]
      _ = 1 := by norm_num
  have hs4 : (i ^ 4) * a = a := by rw [hi4]; ring
  have hs6 : (i ^ 6) * (0 : R) = 0 := by ring
  have hpres := phiU_preserves a (0 : R) i hs4 hs6
  have hsq : ∀ P : R × R, phiU i (phiU i P) = (P.1, -P.2) := by
    intro P
    calc
      phiU i (phiU i P) = phiU (i * i) P := phiU_comp i i P
      _ = phiU (-1) P := by rw [show i * i = -1 by linear_combination hi]
      _ = (P.1, -P.2) := phiU_neg_one P
  refine ⟨hi4, hpres, hsq, ?_⟩
  intro P
  calc
    phiU i (phiU i (phiU i (phiU i P)))
        = phiU i (phiU i (P.1, -P.2)) := by rw [hsq P]
    _ = ((P.1, -P.2).1, -((P.1, -P.2).2)) := by rw [hsq (P.1, -P.2)]
    _ = P := by ext <;> simp

/-- For `ω^2 - ω + 1 = 0` (a primitive sixth root of unity), `phi_ω` is an
order-6 automorphism of `y^2 = x^3 + b` (`j = 0`): `ω^6 = 1`, `phi_ω`
preserves the curve, `phi_ω^3` is negation, and `phi_ω^6 = id`. -/
theorem j0_automorphism_order_six {R : Type*} [CommRing R]
    (b ω : R) (hω : ω ^ 2 - ω + 1 = 0) :
    ω ^ 6 = 1 ∧
    (∀ x y : R, y ^ 2 = x ^ 3 + 0 * x + b →
      (phiU ω (x, y)).2 ^ 2 =
        (phiU ω (x, y)).1 ^ 3 + 0 * (phiU ω (x, y)).1 + b) ∧
    (∀ P : R × R, phiU ω (phiU ω (phiU ω P)) = (P.1, -P.2)) ∧
    (∀ P : R × R,
      phiU ω (phiU ω (phiU ω (phiU ω (phiU ω (phiU ω P))))) = P) := by
  have hω3 : ω ^ 3 = -1 := by
    linear_combination (ω + 1) * hω
  have hω6 : ω ^ 6 = 1 := by
    calc
      ω ^ 6 = (ω ^ 3) ^ 2 := by ring
      _ = (-1) ^ 2 := by rw [hω3]
      _ = 1 := by norm_num
  have hs4 : (ω ^ 4) * (0 : R) = 0 := by ring
  have hs6 : (ω ^ 6) * b = b := by rw [hω6]; ring
  have hpres := phiU_preserves (0 : R) b ω hs4 hs6
  have hcube : ∀ P : R × R, phiU ω (phiU ω (phiU ω P)) = (P.1, -P.2) := by
    intro P
    calc
      phiU ω (phiU ω (phiU ω P))
          = phiU (ω * ω) (phiU ω P) := by
            rw [phiU_comp ω ω (phiU ω P)]
      _ = phiU ((ω * ω) * ω) P := by
            rw [phiU_comp (ω * ω) ω P]
      _ = phiU (-1) P := by
            rw [show (ω * ω) * ω = ω ^ 3 by ring, hω3]
      _ = (P.1, -P.2) := phiU_neg_one P
  refine ⟨hω6, hpres, hcube, ?_⟩
  intro P
  calc
    phiU ω (phiU ω (phiU ω (phiU ω (phiU ω (phiU ω P)))))
        = phiU ω (phiU ω (phiU ω (P.1, -P.2))) := by rw [hcube P]
    _ = ((P.1, -P.2).1, -((P.1, -P.2).2)) := hcube (P.1, -P.2)
    _ = P := by ext <;> simp

/-- **T-8567 target theorem `ECDLP.R374.H2`**: core automorphism
classification package. -/
theorem H2 {R : Type*} [CommRing R] [IsDomain R] :
    (∀ a b u : R, a ≠ 0 → b ≠ 0 → u ^ 4 * a = a → u ^ 6 * b = b →
      u = 1 ∨ u = -1) ∧
    (∀ a i : R, i ^ 2 = -1 → i ^ 4 = 1 ∧
      (∀ x y : R, y ^ 2 = x ^ 3 + a * x + 0 →
        (phiU i (x, y)).2 ^ 2 =
          (phiU i (x, y)).1 ^ 3 + a * (phiU i (x, y)).1 + 0)) ∧
    (∀ b ω : R, ω ^ 2 - ω + 1 = 0 → ω ^ 6 = 1 ∧
      (∀ x y : R, y ^ 2 = x ^ 3 + 0 * x + b →
        (phiU ω (x, y)).2 ^ 2 =
          (phiU ω (x, y)).1 ^ 3 + 0 * (phiU ω (x, y)).1 + b)) := by
  refine ⟨fun a b u ha hb h4 h6 =>
      generic_aut_trichotomy a b u ha hb h4 h6, ?_, ?_⟩
  · intro a i hi
    have h := j1728_automorphism_order_four a i hi
    exact ⟨h.1, h.2.1⟩
  · intro b ω hω
    have h := j0_automorphism_order_six b ω hω
    exact ⟨h.1, h.2.1⟩

end ECDLP.R374
