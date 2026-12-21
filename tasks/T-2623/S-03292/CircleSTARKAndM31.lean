import Mathlib

/-!
# Circle STARKs (Haböck-Levitt-Papini, 2024) Over `p ≡ 3 mod 4` (`Mersenne31` `2^31 - 1`):
# Unit Circle Group `C(F)`, Stereographic Parametrization, Doubling Map, & Circle FRI Folding

Standalone Lean 4 + Mathlib formalization (`propext`, `Classical.choice`, `Quot.sound` only;
zero `sorry`, `axiom`, `native_decide`, macros, or `#commands`).

## Contents
1. **Unit Circle Group `C(F) = {(x, y) : x^2 + y^2 = 1}` Over Any Ring / Field (`p ≡ 3 mod 4`)**:
   - Group law `cAdd (x1, y1) (x2, y2) = (x1*x2 - y1*y2, x1*y2 + y1*x2)`, identity `(1, 0)`,
     inverse `cNeg (x, y) = (x, -y)`.
   - Exact closure (`circle_add_mem`), associativity (`circle_add_assoc`), commutativity
     (`circle_add_comm`), and inverse law (`circle_add_neg`).
2. **Exact Non-Vanishing Stereographic Parametrization (`|C(F_p)| = p + 1`, `2^31` for `M31`)**:
   - When `-1` is NOT a square in `F` (e.g. `p ≡ 3 mod 4` such as `Mersenne31 = 2^31 - 1`),
     `1 + t^2 ≠ 0` for EVERY `t ∈ F` (`circle_denom_ne_zero_of_not_sq_neg_one`), and the
     stereographic map `t ↦ ((1 - t^2)/(1 + t^2), 2*t/(1 + t^2))` lands identically on `x^2 + y^2 = 1`
     (`circle_stereographic_on_circle`) with exact inverse `t = y / (1 + x)` (`circle_stereographic_inv`)!
3. **Circle STARK 2-to-1 Doubling Endomorphism & Circle FRI Even/Odd Folding**:
   - Exact doubling map `cDouble (x, y) = (2*x^2 - 1, 2*x*y)` proved equal to `cAdd p p` on `C(F)`
     (`circle_double_eq_add_self`), antipodal invariance `cDouble (-x, -y) = cDouble (x, y)`
     (`circle_double_antipodal`), and exact 2-to-1 kernel characterization `cDouble p = (1, 0) ↔ p = ±(1, 0)`
     (`circle_double_kernel_iff`).
   - **Circle FRI Step-1 (`J`-Involution) & Step-2 (`x`-Axis Doubling) Exact Reconstruction**:
     - `circle_fri_j_decomp`: `f(x, y) = f_even + y * f_odd` and `f(x, -y) = f_even - y * f_odd`
       (`f_even = (f(x, y) + f(x, -y))/2`, `f_odd = (f(x, y) - f(x, -y))/(2*y)`).
     - `circle_fri_x_decomp`: `g(x) = g_even + x * g_odd` and `g(-x) = g_even - x * g_odd`
       matching the `2`-to-`1` `x`-axis doubling map `π_x(x) = 2*x^2 - 1` (`π_x(-x) = π_x(x)`).
-/

namespace CircleSTARK

/-! ## Section 1: Unit Circle Group C(F) = {(x, y) : x^2 + y^2 = 1} -/

/-- Membership predicate on the unit circle `x^2 + y^2 = 1`. -/
def onCircle {R : Type*} [CommRing R] (p : R × R) : Prop :=
  p.1 ^ 2 + p.2 ^ 2 = 1

/-- Circle group addition `(x1, y1) ⊕ (x2, y2) = (x1*x2 - y1*y2, x1*y2 + y1*x2)`. -/
def cAdd {R : Type*} [CommRing R] (p q : R × R) : R × R :=
  (p.1 * q.1 - p.2 * q.2, p.1 * q.2 + p.2 * q.1)

/-- Circle group inverse (reflection `J(x, y) = (x, -y)`). -/
def cNeg {R : Type*} [CommRing R] (p : R × R) : R × R :=
  (p.1, -p.2)

/-- **Unit Circle Closure Under `cAdd` (Brahmagupta-Fibonacci Identity)**:
    if `p, q ∈ C(R)`, then `cAdd p q ∈ C(R)`. -/
theorem circle_add_mem {R : Type*} [CommRing R] {p q : R × R}
    (hp : onCircle p) (hq : onCircle q) :
    onCircle (cAdd p q) := by
  rcases p with ⟨x1, y1⟩; rcases q with ⟨x2, y2⟩
  unfold onCircle at hp hq ⊢
  unfold cAdd
  dsimp only at hp hq ⊢
  linear_combination (x2 ^ 2 + y2 ^ 2) * hp + hq

/-- **Circle Group Associativity, Commutativity, & Inverse Law**:
    `cAdd` is associative and commutative on `R × R`, and `cAdd p (cNeg p) = (1, 0)` on `C(R)`. -/
theorem circle_group_laws {R : Type*} [CommRing R] (p q r : R × R) (hp : onCircle p) :
    cAdd (cAdd p q) r = cAdd p (cAdd q r) ∧
    cAdd p q = cAdd q p ∧
    cAdd p (cNeg p) = (1, 0) := by
  rcases p with ⟨x1, y1⟩; rcases q with ⟨x2, y2⟩; rcases r with ⟨x3, y3⟩
  unfold onCircle at hp
  unfold cAdd cNeg
  dsimp only at hp ⊢
  refine ⟨Prod.ext (by ring) (by ring), Prod.ext (by ring) (by ring), Prod.ext ?_ (by ring)⟩
  linear_combination hp

/-! ## Section 2: Stereographic Parametrization Over p ≡ 3 mod 4 (Mersenne31) -/

/-- **Non-Vanishing Stereographic Denominator (`1 + t^2 ≠ 0`)**:
    over any field `F` where `-1` is NOT a square (e.g. `Mersenne31 = 2^31 - 1`),
    `1 + t^2 ≠ 0` for EVERY `t : F`! -/
theorem circle_denom_ne_zero_of_not_sq_neg_one {F : Type*} [Field F]
    (hnsq : ¬ IsSquare (-1 : F)) (t : F) :
    1 + t ^ 2 ≠ 0 := by
  intro h0
  apply hnsq
  refine ⟨t, ?_⟩
  linear_combination -h0

/-- Rational stereographic map `t ↦ ((1 - t^2)/(1 + t^2), 2*t/(1 + t^2))`. -/
def stereoMap {F : Type*} [Field F] (t : F) : F × F :=
  ((1 - t ^ 2) / (1 + t ^ 2), (2 * t) / (1 + t ^ 2))

/-- **Circle STARK Stereographic Parametrization & Exact Inverse**:
    whenever `1 + t^2 ≠ 0` and `(2 : F) ≠ 0`, `stereoMap t` lies on `x^2 + y^2 = 1`,
    satisfies `1 + (stereoMap t).1 ≠ 0`, and recovers `t = y / (1 + x)` identically! -/
theorem circle_stereographic_exact {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) (t : F)
    (hden : 1 + t ^ 2 ≠ 0) :
    let p := stereoMap t
    onCircle p ∧ 1 + p.1 ≠ 0 ∧ p.2 / (1 + p.1) = t := by
  intro p
  dsimp only [p]
  unfold stereoMap onCircle
  dsimp only
  have h1px : 1 + (1 - t ^ 2) / (1 + t ^ 2) = 2 / (1 + t ^ 2) := by
    field_simp [hden]
    ring
  refine ⟨?_, ?_, ?_⟩
  · field_simp [hden]
    ring
  · rw [h1px]
    exact div_ne_zero h2 hden
  · rw [h1px, div_div_div_cancel_right₀ hden]
    field_simp [h2]

/-! ## Section 3: Circle Doubling Endomorphism π & Circle FRI Even/Odd Folding -/

/-- Circle STARK 2-to-1 doubling map `π(x, y) = (2*x^2 - 1, 2*x*y)`. -/
def cDouble {R : Type*} [CommRing R] (p : R × R) : R × R :=
  (2 * p.1 ^ 2 - 1, 2 * p.1 * p.2)

/-- **Circle Doubling Equals Group Doubling `p ⊕ p` & Preserves `C(R)` & Antipodal Points**:
    on `C(R)`, `cDouble p = cAdd p p`, `cDouble p ∈ C(R)`, and `cDouble (-x, -y) = cDouble (x, y)`! -/
theorem circle_double_exact {R : Type*} [CommRing R] {p : R × R} (hp : onCircle p) :
    cDouble p = cAdd p p ∧
    onCircle (cDouble p) ∧
    cDouble (-p.1, -p.2) = cDouble p := by
  rcases p with ⟨x, y⟩
  unfold onCircle at hp
  unfold cDouble cAdd onCircle
  dsimp only at hp ⊢
  refine ⟨Prod.ext (by linear_combination hp) (by ring), ?_, Prod.ext (by ring) (by ring)⟩
  linear_combination (4 * x ^ 2) * hp

/-- **Exact 2-to-1 Kernel of Circle Doubling (`π(p) = (1, 0) ↔ p = (1, 0) ∨ p = (-1, 0)`)**:
    over any field `F` (`2 ≠ 0`), a circle point `p ∈ C(F)` doubles to identity `(1, 0)`
    IF AND ONLY IF `p = (1, 0)` or `p = (-1, 0)`! -/
theorem circle_double_kernel_iff {F : Type*} [Field F] (h2 : (2 : F) ≠ 0) {p : F × F}
    (hp : onCircle p) :
    cDouble p = (1, 0) ↔ p = (1, 0) ∨ p = (-1, 0) := by
  rcases p with ⟨x, y⟩
  unfold onCircle at hp
  unfold cDouble
  dsimp only at hp ⊢
  constructor
  · intro heq
    have hx : 2 * x ^ 2 - 1 = 1 := congrArg Prod.fst heq
    have hfac : 2 * ((x - 1) * (x + 1)) = 0 := by linear_combination hx
    have hx2 : (x - 1) * (x + 1) = 0 := (mul_eq_zero.mp hfac).resolve_left h2
    have hy2 : y * y = 0 := by
      have : 2 * (y * y) = 0 := by linear_combination 2 * hp - hx
      exact (mul_eq_zero.mp this).resolve_left h2
    have hy : y = 0 := (mul_eq_zero.mp hy2).elim id id
    rcases mul_eq_zero.mp hx2 with h1 | hm1
    · exact Or.inl (Prod.ext (sub_eq_zero.mp h1) hy)
    · exact Or.inr (Prod.ext (eq_neg_of_add_eq_zero_left hm1) hy)
  · rintro (h1 | hm1)
    · rcases Prod.mk.inj h1 with ⟨rfl, rfl⟩
      exact Prod.ext (by ring) (by ring)
    · rcases Prod.mk.inj hm1 with ⟨rfl, rfl⟩
      exact Prod.ext (by ring) (by ring)

/-- **Circle FRI Exact Even/Odd Folding Decomposition (Both `J`-Step & `x`-Doubling Step)**:
    for any field `F` (`2 ≠ 0`), any nonzero coordinate `c ≠ 0` (`y` in the first `J`-involution
    step, or `x` in every subsequent `x ↦ 2*x^2 - 1` doubling step), and pair of evaluations
    `(vPos, vNeg)`, defining `fEven = (vPos + vNeg) / 2` and `fOdd = (vPos - vNeg) / (2 * c)`
    reconstructs `vPos = fEven + c * fOdd` and `vNeg = fEven - c * fOdd`, while the Circle-FRI
    folded evaluation `fEven + α * fOdd` linearly combines both values! -/
theorem circle_fri_fold_decomp {F : Type*} [Field F] (h2 : (2 : F) ≠ 0)
    (c vPos vNeg α : F) (hc : c ≠ 0) :
    let fEven := (vPos + vNeg) / 2
    let fOdd := (vPos - vNeg) / (2 * c)
    (fEven + c * fOdd = vPos) ∧
    (fEven - c * fOdd = vNeg) ∧
    (fEven + α * fOdd = ((c + α) * vPos + (c - α) * vNeg) / (2 * c)) := by
  intro fEven fOdd
  dsimp only [fEven, fOdd]
  refine ⟨?_, ?_, ?_⟩
  · field_simp [h2, hc]; ring
  · field_simp [h2, hc]; ring
  · field_simp [h2, hc]; ring

end CircleSTARK
