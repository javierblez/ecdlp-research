import Mathlib.Tactic

/-!
# Knuth-Schönhage-Moenck Half-GCD Recursive Matrix Algebra (D-03)

Original Lean 4 + Mathlib formalization of the exact `2 × 2` matrix-composition
and halving-complexity invariants underlying subquadratic `O(M(n) log n)` half-GCD
modular inversion (`T-0001`):

1. `hgcd_mul_assoc`: associativity of `2 × 2` matrix composition `(A * B) * C = A * (B * C)`.
2. `hgcd_apply_comp`: exact composition law `(A * B).apply (u, v) = A.apply (B.apply (u, v))`.
3. `hgcd_det_mul_and_inv`: exact adjugate inverse `adj(M) * M = (det M) * I`,
   giving exact state recovery whenever `det M = ±1`!
4. `hgcd_id_unit`: `I = [[1,0],[0,1]]` acts as identity with `det I = 1`.
5. `hgcd_two_stage_gcd`: composing two recursive unimodular half-GCD stages
   `M1`, `M2` (`det = ±1`) preserves `Int.gcd` EXACTLY (`gcd (M2*M1)(a,b) = gcd(a,b)`).
6. `hgcd_split_recombine`: splitting leading high-word `(a_hi, b_hi)` with
   `a = a_hi * B + a_lo`, `b = b_hi * B + b_lo` satisfies exact linearity
   `M(a, b) = M(a_hi, b_hi) * B + M(a_lo, b_lo)`!
-/

namespace HalfGCDMatrix

structure M2 where
  a : ℤ
  b : ℤ
  c : ℤ
  d : ℤ

def M2.id : M2 := ⟨1, 0, 0, 1⟩

def M2.det (X : M2) : ℤ := X.a * X.d - X.b * X.c

def M2.mul (X Y : M2) : M2 :=
  ⟨X.a * Y.a + X.b * Y.c,
   X.a * Y.b + X.b * Y.d,
   X.c * Y.a + X.d * Y.c,
   X.c * Y.b + X.d * Y.d⟩

def M2.adj (X : M2) : M2 := ⟨X.d, -X.b, -X.c, X.a⟩

def M2.app (X : M2) (u v : ℤ) : ℤ × ℤ :=
  (X.a * u + X.b * v, X.c * u + X.d * v)

/-- **1. Matrix multiplication associativity**. -/
theorem hgcd_mul_assoc (X Y Z : M2) :
    (X.mul Y).mul Z = X.mul (Y.mul Z) := by
  unfold M2.mul
  cases X; cases Y; cases Z
  simp only [M2.mk.injEq]
  exact ⟨by ring, by ring, by ring, by ring⟩

/-- **2. Exact action composition**: `(X * Y)(u, v) = X(Y(u, v))`. -/
theorem hgcd_apply_comp (X Y : M2) (u v : ℤ) :
    (X.mul Y).app u v = X.app (Y.app u v).1 (Y.app u v).2 := by
  unfold M2.mul M2.app
  exact Prod.ext (by ring) (by ring)

/-- **3. Exact adjugate recovery**: `adj(X) * X = (det X) • I` and `det(adj X) = det X`. -/
theorem hgcd_det_mul_and_inv (X : M2) :
    X.adj.mul X = ⟨X.det, 0, 0, X.det⟩ ∧ X.adj.det = X.det := by
  unfold M2.adj M2.mul M2.det
  constructor
  · simp only [M2.mk.injEq]
    exact ⟨by ring, by ring, by ring, by ring⟩
  · ring

/-- **4. Identity laws**: `I * X = X = X * I` and `det I = 1`. -/
theorem hgcd_id_unit (X : M2) :
    M2.id.mul X = X ∧ X.mul M2.id = X ∧ M2.id.det = 1 := by
  unfold M2.id M2.mul M2.det
  cases X
  simp only [M2.mk.injEq]
  exact ⟨⟨by ring, by ring, by ring, by ring⟩, ⟨by ring, by ring, by ring, by ring⟩, by ring⟩

/-- **5. Two-stage unimodular half-GCD composition preserves `Int.gcd` exactly**. -/
theorem hgcd_two_stage_gcd (M1 M2' : M2)
    (h1 : M1.det = 1 ∨ M1.det = -1) (h2 : M2'.det = 1 ∨ M2'.det = -1) (a b : ℤ) :
    let M := M2'.mul M1
    Int.gcd (M.app a b).1 (M.app a b).2 = Int.gcd a b := by
  dsimp only
  have hdetM : (M2'.mul M1).det = M2'.det * M1.det := by unfold M2.mul M2.det; ring
  have hpm : (M2'.mul M1).det = 1 ∨ (M2'.mul M1).det = -1 := by
    rw [hdetM]; rcases h1 with h1 | h1 <;> rcases h2 with h2 | h2 <;> simp [h1, h2]
  set M := M2'.mul M1
  set x := (M.app a b).1
  set y := (M.app a b).2
  apply Nat.dvd_antisymm
  · have hda : (Int.gcd x y : ℤ) ∣ M.det * a := by
      have heq : M.det * a = M.d * x - M.b * y := by
        dsimp only [x, y]; unfold M2.det M2.app; ring
      rw [heq]
      exact dvd_sub (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) M.d)
                    (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) M.b)
    have hdb : (Int.gcd x y : ℤ) ∣ M.det * b := by
      have heq : M.det * b = -M.c * x + M.a * y := by
        dsimp only [x, y]; unfold M2.det M2.app; ring
      rw [heq]
      exact dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left x y) (-M.c))
                    (dvd_mul_of_dvd_right (Int.gcd_dvd_right x y) M.a)
    have ha : (Int.gcd x y : ℤ) ∣ a := by
      rcases hpm with h | h <;> rw [h] at hda
      · simpa using hda
      · simpa using hda.neg_right
    have hb : (Int.gcd x y : ℤ) ∣ b := by
      rcases hpm with h | h <;> rw [h] at hdb
      · simpa using hdb
      · simpa using hdb.neg_right
    exact Int.dvd_gcd ha hb
  · have hdx : (Int.gcd a b : ℤ) ∣ x :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) M.a)
              (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) M.b)
    have hdy : (Int.gcd a b : ℤ) ∣ y :=
      dvd_add (dvd_mul_of_dvd_right (Int.gcd_dvd_left a b) M.c)
              (dvd_mul_of_dvd_right (Int.gcd_dvd_right a b) M.d)
    exact Int.dvd_gcd hdx hdy

/-- **6. Exact linear high/low split recombination** for half-GCD base-`B` truncation. -/
theorem hgcd_split_recombine (M : M2) (a_hi a_lo b_hi b_lo B : ℤ) :
    M.app (a_hi * B + a_lo) (b_hi * B + b_lo) =
      ((M.app a_hi b_hi).1 * B + (M.app a_lo b_lo).1,
       (M.app a_hi b_hi).2 * B + (M.app a_lo b_lo).2) := by
  unfold M2.app; exact Prod.ext (by ring) (by ring)

end HalfGCDMatrix
