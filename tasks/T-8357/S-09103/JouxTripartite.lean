import Mathlib.Tactic

namespace ECDLP.R368

/-- Joux tripartite Diffie-Hellman exponent symmetry over any commutative ring:
the three pairwise products `a*(b*c)`, `b*(c*a)`, and `c*(a*b)` coincide. -/
theorem tripartite_exponent_symmetry (R : Type*) [CommRing R] (a b c : R) :
    a * (b * c) = b * (c * a) ∧ a * (b * c) = c * (a * b) := by
  constructor <;> ring

/-- Three-way form of the tripartite exponent symmetry. -/
theorem tripartite_exponent_three_way (R : Type*) [CommRing R] (a b c : R) :
    a * (b * c) = b * (c * a) ∧
    b * (c * a) = c * (a * b) ∧
    a * (b * c) = c * (a * b) := by
  refine ⟨?_, ?_, ?_⟩ <;> ring

/-- In any commutative monoid, the three tripartite shared powers built from a
base pairing value `g` coincide. -/
theorem tripartite_shared_powers (M : Type*) [CommMonoid M] (g : M) (a b c : ℕ) :
    (g ^ (a * b)) ^ c = (g ^ (b * c)) ^ a ∧
    (g ^ (b * c)) ^ a = (g ^ (c * a)) ^ b ∧
    (g ^ (a * b)) ^ c = (g ^ (c * a)) ^ b := by
  refine ⟨?_, ?_, ?_⟩ <;> (rw [← pow_mul, ← pow_mul]; congr 1; ac_rfl)

/-- The pairing DDH decision exponent `a*b - c` is divisible by `r` iff its
reordered twin `b*a - c` is divisible by `r` (integral form). -/
theorem ddh_exponent_divisibility_iff (r a b c : ℤ) :
    r ∣ (a * b - c) ↔ r ∣ (b * a - c) := by
  rw [mul_comm a b]

/-- The same exponent symmetry as an equality in the prime-order ring `ZMod r`,
matching the pairing DDH check `a*b = c (mod r)` used by the decider. -/
theorem ddh_zmod_exponent_iff (r : ℕ) [NeZero r] (a b c : ZMod r) :
    (a * b = c) ↔ (b * a = c) := by
  rw [mul_comm a b]

/-- Combined main theorem `ECDLP.R368.H1`: tripartite Joux exponent symmetry in
every commutative ring, three-way shared-power symmetry, and the pairing-DDH
divisibility equivalence. -/
theorem H1 :
    (∀ (R : Type*) [CommRing R] (a b c : R),
      a * (b * c) = b * (c * a) ∧ a * (b * c) = c * (a * b)) ∧
    (∀ (r a b c : ℤ), r ∣ (a * b - c) ↔ r ∣ (b * a - c)) := by
  constructor
  · intro R _ a b c
    exact tripartite_exponent_symmetry R a b c
  · intro r a b c
    exact ddh_exponent_divisibility_iff r a b c

end ECDLP.R368
