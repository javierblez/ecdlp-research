import Mathlib.Tactic

/-!
# Constant-Time Montgomery Ladder Invariant and `x`-Only Differential Doubling/Addition (D-03)

Original Lean 4 + Mathlib formalization of the loop invariant driving constant-time
Montgomery ladder scalar multiplication plus the exact `x`-only doubling identity
on Montgomery curves `B * y^2 = x^3 + A * x^2 + x`:

1. `ladder_step_bit0`: bit `0` maps `(m•P, (m+1)•P)` to `(2m•P, (2m+1)•P)`.
2. `ladder_step_bit1`: bit `1` maps `(m•P, (m+1)•P)` to `((2m+1)•P, (2m+2)•P)`.
3. `ladder_preserves_diff`: for ANY secret bit `b : Bool`, the difference
   `R1 - R0 = P` is strictly invariant across the step.
4. `ladder_fold_correct`: folding `ladderStep` over any MSB-first bit list
   `bs : List Bool` from `(0, P)` yields `(bitsVal bs • P, (bitsVal bs + 1) • P)`.
5. `mont_xdbl_exact`: exact `x`-only Montgomery doubling formula: for any point
   `(x, y)` on `B * y^2 = x^3 + A * x^2 + x`, `(x^2 - 1)^2` and `4*x*(x^2 + A*x + 1)`
   match the slope-based doubling abscissa `x(2P)` identically!
6. `mont_xadd_proj_homog`: projective homogeneity of Montgomery differential addition
   `(X_+, Z_+) = (Z_- * (X1*X2 - Z1*Z2)^2, X_- * (X1*Z2 - Z1*X2)^2)` under scaling
   `(X1, Z1) ↦ (λ * X1, λ * Z1)` (scales both coordinates by `λ^2`!).
-/

namespace MontgomeryLadderInv

/-- One constant-time Montgomery ladder step on group state `(R0, R1)`. -/
def ladderStep {G : Type*} [AddCommGroup G] (s : G × G) (b : Bool) : G × G :=
  if b then (s.1 + s.2, s.2 + s.2) else (s.1 + s.1, s.1 + s.2)

/-- MSB-first natural-number value of a bit list starting from accumulator `acc`. -/
def bitsValAcc (acc : ℕ) : List Bool → ℕ
  | [] => acc
  | b :: bs => bitsValAcc (2 * acc + if b then 1 else 0) bs

/-- **1. Bit-0 ladder transition**: `(m•P, (m+1)•P) ↦ (2m•P, (2m+1)•P)`. -/
theorem ladder_step_bit0 {G : Type*} [AddCommGroup G] (P : G) (m : ℕ) :
    ladderStep (m • P, (m + 1) • P) false = ((2 * m) • P, (2 * m + 1) • P) := by
  simp only [ladderStep, Bool.false_eq_true, ↓reduceIte, Prod.mk.injEq]
  constructor
  · rw [← add_nsmul]; congr 1; omega
  · rw [← add_nsmul]; congr 1; omega

/-- **2. Bit-1 ladder transition**: `(m•P, (m+1)•P) ↦ ((2m+1)•P, (2m+2)•P)`. -/
theorem ladder_step_bit1 {G : Type*} [AddCommGroup G] (P : G) (m : ℕ) :
    ladderStep (m • P, (m + 1) • P) true = ((2 * m + 1) • P, (2 * m + 2) • P) := by
  simp only [ladderStep, ↓reduceIte, Prod.mk.injEq]
  constructor
  · rw [← add_nsmul]; congr 1; omega
  · rw [← add_nsmul]; congr 1; omega

/-- **3. Bit-independent difference invariant**: `R1 - R0 = P` for both `false` and `true`. -/
theorem ladder_preserves_diff {G : Type*} [AddCommGroup G] (R0 R1 : G) (b : Bool) :
    (ladderStep (R0, R1) b).2 - (ladderStep (R0, R1) b).1 = R1 - R0 := by
  cases b <;> simp only [ladderStep, Bool.false_eq_true, ↓reduceIte] <;> abel

/-- **4. Full Montgomery ladder correctness** over any MSB-first bit list. -/
theorem ladder_fold_acc_correct {G : Type*} [AddCommGroup G] (P : G) :
    ∀ (bs : List Bool) (m : ℕ),
      bs.foldl ladderStep (m • P, (m + 1) • P) =
        (bitsValAcc m bs • P, (bitsValAcc m bs + 1) • P)
  | [], m => rfl
  | false :: bs, m => by
    simp only [List.foldl_cons, bitsValAcc, Bool.false_eq_true, ↓reduceIte, add_zero]
    rw [ladder_step_bit0]
    exact ladder_fold_acc_correct P bs (2 * m)
  | true :: bs, m => by
    simp only [List.foldl_cons, bitsValAcc, ↓reduceIte]
    rw [ladder_step_bit1]
    have := ladder_fold_acc_correct P bs (2 * m + 1)
    simpa [add_assoc] using this

/-- **5. Exact `x`-only Montgomery doubling identity** over any `CommRing R`. -/
theorem mont_xdbl_exact {R : Type*} [CommRing R] {A B x y : R}
    (hc : B * y ^ 2 = x ^ 3 + A * x ^ 2 + x) :
    let num_slope := 3 * x ^ 2 + 2 * A * x + 1
    let den_slope := 2 * B * y
    (den_slope ^ 2) * (x ^ 2 - 1) ^ 2 =
      (4 * x * (x ^ 2 + A * x + 1)) * (B * num_slope ^ 2 - (A + 2 * x) * den_slope ^ 2) := by
  dsimp only
  linear_combination
    4 * B * (x ^ 2 - 1) ^ 2 * hc +
    16 * B * x * (A + 2 * x) * (x ^ 2 + A * x + 1) * hc

/-- **6. Projective homogeneity of Montgomery differential addition**. -/
theorem mont_xadd_proj_homog {R : Type*} [CommRing R] (lam X1 Z1 X2 Z2 Xm Zm : R) :
    let X := Zm * (lam * X1 * X2 - lam * Z1 * Z2) ^ 2
    let Z := Xm * (lam * X1 * Z2 - lam * Z1 * X2) ^ 2
    (X, Z) = (lam ^ 2 * (Zm * (X1 * X2 - Z1 * Z2) ^ 2),
              lam ^ 2 * (Xm * (X1 * Z2 - Z1 * X2) ^ 2)) := by
  dsimp only
  ext <;> ring

end MontgomeryLadderInv
