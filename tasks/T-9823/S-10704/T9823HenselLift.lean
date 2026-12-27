import Mathlib.Tactic
import Mathlib.Data.ZMod.Basic

/-!
# T-9823: Newton-Hensel Lifting Theorem for Elliptic Curves `E_{a,b} mod p^2`

Self-contained Lean 4 formalization over an arbitrary commutative ring `R` (`[CommRing R]`)
with an element `p : R` satisfying `p ^ 2 = 0` (abstracting `ZMod (p ^ 2)`).

Defines the Newton-Hensel lift:
  `henselLift a b x y u := y - u * (y ^ 2 - (x ^ 3 + a * x + b))`
and proves:
1. Exact curve soundness mod `p^2`: `(henselLift a b x y u) ^ 2 = x ^ 3 + a * x + b`;
2. Congruence preservation mod `p`: `henselLift a b x y u = y + p * (-u * k)`;
3. Uniqueness of the Hensel lift: any `y' = y + p * t` with `(y') ^ 2 = x ^ 3 + a * x + b`
   equals `henselLift a b x y u`;
4. Combined `ExistsUnique` formulation, idempotence on exact points, independence of the
   approximate inverse `u`, negation-equivariance, curve-parameter `(a, b)` perturbation
   compatibility, and direct instantiation to `ZMod (p ^ 2)`.
-/

namespace ECDLP.HenselLift

/-- Short Weierstrass curve predicate `y^2 = x^3 + a * x + b` over any commutative ring `R`. -/
def OnWeierstrass {R : Type*} [CommRing R] (a b x y : R) : Prop :=
  y ^ 2 = x ^ 3 + a * x + b

/-- Newton-Hensel lift `y_tilde(a, b, x, y, u) = y - u * (y^2 - (x^3 + a * x + b))`. -/
def henselLift {R : Type*} [CommRing R] (a b x y u : R) : R :=
  y - u * (y ^ 2 - (x ^ 3 + a * x + b))

/-- 1. Exact curve soundness mod `p^2`: under `p^2 = 0`, `y^2 - (x^3 + a*x + b) = p*k`,
and `2*y*u = 1 + p*m`, the Newton-Hensel lift lies exactly on `y^2 = x^3 + a*x + b`. -/
theorem henselLift_sound {R : Type*} [CommRing R]
    (p a b x y u k m : R)
    (hp2 : p ^ 2 = 0)
    (hE : y ^ 2 - (x ^ 3 + a * x + b) = p * k)
    (hu : 2 * y * u = 1 + p * m) :
    (henselLift a b x y u) ^ 2 = x ^ 3 + a * x + b := by
  unfold henselLift
  rw [hE]
  linear_combination hE - p * k * hu + (u ^ 2 * k ^ 2 - m * k) * hp2

/-- Equivalent `OnWeierstrass` packaging of `henselLift_sound`. -/
theorem henselLift_onWeierstrass {R : Type*} [CommRing R]
    (p a b x y u k m : R)
    (hp2 : p ^ 2 = 0)
    (hE : y ^ 2 - (x ^ 3 + a * x + b) = p * k)
    (hu : 2 * y * u = 1 + p * m) :
    OnWeierstrass a b x (henselLift a b x y u) :=
  henselLift_sound p a b x y u k m hp2 hE hu

/-- 2. Congruence preservation mod `p`: under `y^2 - (x^3 + a*x + b) = p*k`,
`henselLift a b x y u = y + p * (-u * k)`. -/
theorem henselLift_congr {R : Type*} [CommRing R]
    (p a b x y u k : R)
    (hE : y ^ 2 - (x ^ 3 + a * x + b) = p * k) :
    henselLift a b x y u = y + p * (-u * k) := by
  unfold henselLift
  rw [hE]
  ring

/-- 3. Uniqueness of the Hensel lift: under `p^2 = 0`, `y^2 - (x^3 + a*x + b) = p*k`,
and `2*y*u = 1 + p*m`, any `y' = y + p*t` on the curve equals `henselLift a b x y u`. -/
theorem henselLift_unique {R : Type*} [CommRing R]
    (p a b x y u k m y' t : R)
    (hp2 : p ^ 2 = 0)
    (hE : y ^ 2 - (x ^ 3 + a * x + b) = p * k)
    (hu : 2 * y * u = 1 + p * m)
    (hy' : y' ^ 2 = x ^ 3 + a * x + b)
    (ht : y' = y + p * t) :
    y' = henselLift a b x y u := by
  unfold henselLift
  rw [hE, ht]
  rw [ht] at hy'
  linear_combination u * hy' - u * hE - p * t * hu - (m * t + u * t ^ 2) * hp2

/-- 4. Combined existence and uniqueness (`ExistsUnique`) of the Hensel lift in `R`. -/
theorem existsUnique_henselLift {R : Type*} [CommRing R]
    (p a b x y u k m : R)
    (hp2 : p ^ 2 = 0)
    (hE : y ^ 2 - (x ^ 3 + a * x + b) = p * k)
    (hu : 2 * y * u = 1 + p * m) :
    ∃! y' : R, (∃ t : R, y' = y + p * t) ∧ y' ^ 2 = x ^ 3 + a * x + b := by
  refine ⟨henselLift a b x y u,
    ⟨⟨-u * k, henselLift_congr p a b x y u k hE⟩,
      henselLift_sound p a b x y u k m hp2 hE hu⟩, ?_⟩
  rintro y' ⟨⟨t, ht⟩, hy'⟩
  exact henselLift_unique p a b x y u k m y' t hp2 hE hu hy' ht

/-- 5. Idempotence: if `(x, y)` already lies exactly on `E_{a,b}(R)`, `henselLift` fixes `y`. -/
theorem henselLift_of_onWeierstrass {R : Type*} [CommRing R]
    (a b x y u : R)
    (hOn : OnWeierstrass a b x y) :
    henselLift a b x y u = y := by
  unfold henselLift
  unfold OnWeierstrass at hOn
  rw [hOn]
  ring

/-- 6. Independence of the approximate inverse representative `u`: any two `u1, u2` satisfying
`2 * y * u_i = 1 + p * m_i` produce the identical lifted coordinate. -/
theorem henselLift_indep_u {R : Type*} [CommRing R]
    (p a b x y u1 u2 k m1 m2 : R)
    (hp2 : p ^ 2 = 0)
    (hE : y ^ 2 - (x ^ 3 + a * x + b) = p * k)
    (hu1 : 2 * y * u1 = 1 + p * m1)
    (hu2 : 2 * y * u2 = 1 + p * m2) :
    henselLift a b x y u1 = henselLift a b x y u2 :=
  henselLift_unique p a b x y u2 k m2 (henselLift a b x y u1) (-u1 * k) hp2 hE hu2
    (henselLift_sound p a b x y u1 k m1 hp2 hE hu1)
    (henselLift_congr p a b x y u1 k hE)

/-- 7. Negation-equivariance: lifting `-P = (x, -y)` with inverse `-u` yields `-henselLift`. -/
theorem henselLift_neg {R : Type*} [CommRing R]
    (a b x y u : R) :
    henselLift a b x (-y) (-u) = -henselLift a b x y u := by
  unfold henselLift
  ring

/-- 8. Curve-parameter perturbation soundness (e.g. Smart's non-canonical lift `a + p*da, b + p*db`):
perturbing `(a, b)` by `p * (da, db)` yields a valid exact lift on the perturbed curve. -/
theorem henselLift_perturbed_sound {R : Type*} [CommRing R]
    (p a b da db x y u k m : R)
    (hp2 : p ^ 2 = 0)
    (hE : y ^ 2 - (x ^ 3 + a * x + b) = p * k)
    (hu : 2 * y * u = 1 + p * m) :
    (henselLift (a + p * da) (b + p * db) x y u) ^ 2 =
      x ^ 3 + (a + p * da) * x + (b + p * db) := by
  have hE' : y ^ 2 - (x ^ 3 + (a + p * da) * x + (b + p * db)) =
      p * (k - da * x - db) := by
    linear_combination hE
  exact henselLift_sound p (a + p * da) (b + p * db) x y u (k - da * x - db) m hp2 hE' hu

/-- 9. Explicit shift under curve-parameter perturbation `(a + p*da, b + p*db)`. -/
theorem henselLift_perturbed_shift {R : Type*} [CommRing R]
    (p a b da db x y u : R) :
    henselLift (a + p * da) (b + p * db) x y u =
      henselLift a b x y u + p * (u * (da * x + db)) := by
  unfold henselLift
  ring

/-- 10. Concrete `ZMod (p ^ 2)` nilpotency: `(p : ZMod (p ^ 2)) ^ 2 = 0`. -/
theorem zmod_sq_eq_zero (p : ℕ) : ((p : ZMod (p ^ 2)) ^ 2) = 0 := by
  rw [← Nat.cast_pow]
  exact ZMod.natCast_self (p ^ 2)

/-- 11. Concrete `ZMod (p ^ 2)` instantiation of existence, soundness, and uniqueness. -/
theorem zmod_henselLift_existsUnique (p : ℕ)
    (a b x y u k m : ZMod (p ^ 2))
    (hE : y ^ 2 - (x ^ 3 + a * x + b) = (p : ZMod (p ^ 2)) * k)
    (hu : 2 * y * u = 1 + (p : ZMod (p ^ 2)) * m) :
    ∃! y' : ZMod (p ^ 2),
      (∃ t : ZMod (p ^ 2), y' = y + (p : ZMod (p ^ 2)) * t) ∧
      y' ^ 2 = x ^ 3 + a * x + b :=
  existsUnique_henselLift (p : ZMod (p ^ 2)) a b x y u k m (zmod_sq_eq_zero p) hE hu

end ECDLP.HenselLift
