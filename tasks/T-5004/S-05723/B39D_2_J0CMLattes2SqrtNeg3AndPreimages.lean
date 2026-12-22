import Mathlib.Algebra.Field.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Ring

namespace B39D_2

def lattesSqrtNeg3 {F : Type*} [Field F] (b t : F) : F :=
  -(t + 4 * b) ^ 3 / (27 * t ^ 2)

def lattes2 {F : Type*} [Field F] (b t : F) : F :=
  t * (t - 8 * b) ^ 3 / (64 * (t + b) ^ 3)

/-- Exact degree-12 `j = 0` `G_6`-quotient CM Lattès map `L_{2√-3}(t) = L_2(L_{√-3}(t))` on `ℙ^1`. -/
def lattes2SqrtNeg3 {F : Type*} [Field F] (b t : F) : F :=
  -(t + 4 * b) ^ 3 * (t ^ 3 + 228 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3) ^ 3 /
  (1728 * t ^ 2 * (t + b) ^ 3 * (t - 8 * b) ^ 6)

/-- `j = 0` Degree-12 CM Lattès Map `L_{2√-3}(t)`, Exact `E[2]`-Preimage Factorization
    `L_{√-3}(t) + b = -(t + b)*(t - 8*b)^2 / (27*t^2)` & Sextic-Twist Scale Equivariance Theorem. -/
theorem j0_cm_lattes_2sqrt_neg3_and_preimages {F : Type*} [Field F]
    (b : F) (h2 : (2 : F) ≠ 0) (h3 : (3 : F) ≠ 0) :
    (∀ t : F, t ≠ 0 →
      lattesSqrtNeg3 b t + b = -(t + b) * (t - 8 * b) ^ 2 / (27 * t ^ 2) ∧
      (lattesSqrtNeg3 b t + b = 0 ↔ t = -b ∨ t = 8 * b)) ∧
    (∀ t : F, t ≠ 0 → t + b ≠ 0 → t - 8 * b ≠ 0 →
      lattes2 b (lattesSqrtNeg3 b t) = lattes2SqrtNeg3 b t) ∧
    (∀ u t : F, u ≠ 0 → t ≠ 0 → t + b ≠ 0 → t - 8 * b ≠ 0 →
      lattesSqrtNeg3 (u ^ 6 * b) (u ^ 6 * t) = u ^ 6 * lattesSqrtNeg3 b t ∧
      lattes2SqrtNeg3 (u ^ 6 * b) (u ^ 6 * t) = u ^ 6 * lattes2SqrtNeg3 b t) := by
  have h27 : (27 : F) ≠ 0 := by rw [show (27 : F) = 3 ^ 3 by ring]; exact pow_ne_zero 3 h3
  have h64 : (64 : F) ≠ 0 := by rw [show (64 : F) = 2 ^ 6 by ring]; exact pow_ne_zero 6 h2
  have h1728 : (1728 : F) ≠ 0 := by
    rw [show (1728 : F) = 2 ^ 6 * 3 ^ 3 by ring]
    exact mul_ne_zero (pow_ne_zero 6 h2) (pow_ne_zero 3 h3)
  have haddb : ∀ t : F, t ≠ 0 →
      lattesSqrtNeg3 b t + b = -(t + b) * (t - 8 * b) ^ 2 / (27 * t ^ 2) := fun t ht => by
    unfold lattesSqrtNeg3; field_simp [h27, ht]; ring
  refine ⟨?_, ?_, ?_⟩
  · intro t ht
    refine ⟨haddb t ht, ?_⟩
    rw [haddb t ht]
    have hden : 27 * t ^ 2 ≠ 0 := mul_ne_zero h27 (pow_ne_zero 2 ht)
    constructor
    · intro h0
      have hnum : -(t + b) * (t - 8 * b) ^ 2 = 0 := (div_eq_zero_iff.mp h0).resolve_right hden
      rcases mul_eq_zero.mp hnum with h1 | h2'
      · left; exact eq_neg_of_add_eq_zero_left (neg_eq_zero.mp h1)
      · right
        have : t - 8 * b = 0 := by by_contra hne; exact pow_ne_zero 2 hne h2'
        exact sub_eq_zero.mp this
    · rintro (rfl | rfl) <;> simp
  · intro t ht htb ht8
    have hsub8 : lattesSqrtNeg3 b t - 8 * b =
        -(t ^ 3 + 228 * b * t ^ 2 + 48 * b ^ 2 * t + 64 * b ^ 3) / (27 * t ^ 2) := by
      unfold lattesSqrtNeg3; field_simp [h27, ht]; ring
    change lattesSqrtNeg3 b t * (lattesSqrtNeg3 b t - 8 * b) ^ 3 / (64 * (lattesSqrtNeg3 b t + b) ^ 3) =
      lattes2SqrtNeg3 b t
    rw [haddb t ht, hsub8]
    unfold lattesSqrtNeg3 lattes2SqrtNeg3
    field_simp [h27, h64, h1728, ht, htb, ht8]; ring
  · intro u t hu ht htb ht8
    have hu6 : u ^ 6 ≠ 0 := pow_ne_zero 6 hu
    have htb' : u ^ 6 * t + u ^ 6 * b ≠ 0 := by rw [← mul_add]; exact mul_ne_zero hu6 htb
    have ht8' : u ^ 6 * t - 8 * (u ^ 6 * b) ≠ 0 := by
      have : u ^ 6 * t - 8 * (u ^ 6 * b) = u ^ 6 * (t - 8 * b) := by ring
      rw [this]; exact mul_ne_zero hu6 ht8
    constructor
    · unfold lattesSqrtNeg3; field_simp [h27, ht, hu6]
    · unfold lattes2SqrtNeg3; field_simp [h1728, ht, htb, ht8, htb', ht8', hu6]

end B39D_2
