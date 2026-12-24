import Mathlib.Tactic

/-!
# T-8375 companion: elliptic-curve chameleon-hash trapdoor collisions and collision-to-ECDLP extraction

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, or custom syntax) in namespace `ECDLP.R369`
proving `ECDLP.R369.H3`: trapdoor collision finding
`t2' = t1 + (m1 - m2)*x^{-1}` preserves `m + t*x`, and any nontrivial
collision `r | ((m1+t1*x)-(m2+t2*x))` with `(t2-t1)*inv ≡ 1 (mod r)`
extracts `x ≡ (m1-m2)*inv (mod r)`.
-/

namespace ECDLP.R369

/-- Chameleon hash scalar `H(m,t,x) = m + t*x`. -/
def chash {R : Type*} [CommRing R] (m t x : R) : R := m + t * x

/-- **T-8375 target theorem `ECDLP.R369.H3`**: trapdoor collision equivalence
and collision-to-ECDLP key extraction. -/
theorem H3 {R : Type*} [CommRing R]
    (m1 m2 t1 t2 t2' x xinv inv r : R)
    (hx : x * xinv = 1)
    (ht2 : t2' = t1 + (m1 - m2) * xinv)
    (hcol : r ∣ (chash m1 t1 x - chash m2 t2 x))
    (hinv : r ∣ ((t2 - t1) * inv - 1)) :
    chash m2 t2' x = chash m1 t1 x ∧
    r ∣ (x - (m1 - m2) * inv) := by
  constructor
  · rw [ht2]
    dsimp only [chash]
    linear_combination (m1 - m2) * hx
  · have hcomb : r ∣ (chash m1 t1 x - chash m2 t2 x) * inv +
        ((t2 - t1) * inv - 1) * x :=
      dvd_add (dvd_mul_of_dvd_left hcol inv)
        (dvd_mul_of_dvd_left hinv x)
    have heq : (chash m1 t1 x - chash m2 t2 x) * inv +
        ((t2 - t1) * inv - 1) * x =
        -(x - (m1 - m2) * inv) := by
      dsimp only [chash]
      ring
    rw [heq] at hcomb
    exact dvd_neg.mp hcomb

/-- Trapdoor collision-finding law isolated: the new opening `t2'` matches
the same chameleon hash as `(m1,t1)`. -/
theorem chameleon_collision {R : Type*} [CommRing R]
    (m1 m2 t1 x xinv : R) (hx : x * xinv = 1) :
    chash m2 (t1 + (m1 - m2) * xinv) x = chash m1 t1 x := by
  dsimp only [chash]
  linear_combination (m1 - m2) * hx

/-- Collision extraction isolated (without trapdoor collision-finding
hypotheses): a nontrivial collision with inverse condition extracts `x`. -/
theorem chameleon_extract {R : Type*} [CommRing R]
    (m1 m2 t1 t2 x inv r : R)
    (hcol : r ∣ (chash m1 t1 x - chash m2 t2 x))
    (hinv : r ∣ ((t2 - t1) * inv - 1)) :
    r ∣ (x - (m1 - m2) * inv) := by
  have hcomb : r ∣ (chash m1 t1 x - chash m2 t2 x) * inv +
        ((t2 - t1) * inv - 1) * x :=
      dvd_add (dvd_mul_of_dvd_left hcol inv)
        (dvd_mul_of_dvd_left hinv x)
  have heq : (chash m1 t1 x - chash m2 t2 x) * inv +
        ((t2 - t1) * inv - 1) * x =
        -(x - (m1 - m2) * inv) := by
      dsimp only [chash]
      ring
  rw [heq] at hcomb
  exact dvd_neg.mp hcomb

end ECDLP.R369
