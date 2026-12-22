import Mathlib

namespace ECDLP.R321

/-- Core anomalous-trace and p-adic linearization identity over Int:
    p + 1 - t = p <-> t = 1, and (1 + a*p)*(1 + b*p) - (1 + (a + b)*p) = a*b*p^2. -/
theorem H1 (p t a b : ℤ) :
    (p + 1 - t = p ↔ t = 1) ∧
    (1 + a * p) * (1 + b * p) - (1 + (a + b) * p) = a * b * p ^ 2 := by
  constructor
  · constructor
    · intro h; omega
    · intro h; subst h; ring
  · ring

/-- General commutative-ring form of H1. -/
theorem H1_ring {R : Type*} [CommRing R] (p t a b : R) :
    (p + 1 - t = p ↔ t = 1) ∧
    (1 + a * p) * (1 + b * p) - (1 + (a + b) * p) = a * b * p ^ 2 := by
  constructor
  · constructor
    · intro h; linear_combination -h
    · intro h; rw [h]; ring
  · ring

/-- Inductive p-adic formal-group linearization: (1 + a*p)^k == 1 + k*a*p (mod p^2). -/
theorem H1_pow_linearization (p a : ℤ) (k : ℕ) :
    p ^ 2 ∣ ((1 + a * p) ^ k - (1 + (k : ℤ) * a * p)) := by
  induction k with
  | zero =>
    refine ⟨0, ?_⟩
    simp
  | succ n ih =>
    rcases ih with ⟨q, hq⟩
    refine ⟨q * (1 + a * p) + (n : ℤ) * a ^ 2, ?_⟩
    have hstep : (1 + a * p) ^ (n + 1) = (1 + a * p) ^ n * (1 + a * p) := pow_succ (1 + a * p) n
    have hcast : ((n + 1 : ℕ) : ℤ) = (n : ℤ) + 1 := Nat.cast_succ n
    rw [hstep, hcast]
    linear_combination (1 + a * p) * hq

/-- Formal-group scalar multiplication mod p^2: if zQ == k * zP (mod p^2) where zP = p*u and
    zQ = p*v lie in p*Z/p^2*Z (with p != 0), then v == k * u (mod p), giving Smart's ratio. -/
theorem H1_smart_ratio_congruence (p u v k : ℤ) (hp : p ≠ 0)
    (hdiv : p ^ 2 ∣ (p * v - k * (p * u))) :
    p ∣ (v - k * u) := by
  rcases hdiv with ⟨m, hm⟩
  refine ⟨m, ?_⟩
  have heq : p * (v - k * u) = p * (p * m) := by
    linear_combination hm
  exact mul_left_cancel₀ hp heq

/-- Additive formal-group homomorphism mod p^2:
    if F(z1, z2) = z1 + z2 + c * z1 * z2 * (z1 + z2), then on p*Z, F(p*a, p*b) == p*(a + b) (mod p^2). -/
theorem H1_formal_group_add (p a b c : ℤ) :
    p ^ 2 ∣ (((p * a) + (p * b) + c * (p * a) * (p * b) * (p * a + p * b)) - p * (a + b)) := by
  refine ⟨c * a * b * (a + b) * p, ?_⟩
  ring

end ECDLP.R321
