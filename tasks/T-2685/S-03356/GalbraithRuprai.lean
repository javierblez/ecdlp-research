import Mathlib.Data.ZMod.Basic
import Mathlib.Algebra.Field.ZMod
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic

/-!
# Galbraith-Pollard-Ruprai (2010) 4-Kangaroo Equivalence-Class Interval ECDLP

Standalone Lean 4 + Mathlib formalization for T-2685 (D-01), building on
S-00958 (generic collision probability upper bound) and complementing T-0829
(classical 2-kangaroo interval ECDLP).

Formalizes:
1. Prime-order abelian group `G` (odd prime `r`) with negation equivalence class
   `{X, -X}`: equivalence relation proof, signed trail representation
   `s • (a • P + b • Q)` with `s ∈ {+1, -1}`, exact equivalence with negation
   class collision, exact signed-collision extraction
   `n = (s₁*a₁ - s₂*a₂) * (s₂*b₂ - s₁*b₁)⁻¹` in `ZMod r`, direct group
   verification `[n]P = Q`, uniqueness, and degeneracy characterization.
2. Exact interval-centering shift `Q' = Q - M • P` mapping `[0, 2M]` to `[-M, M]`,
   exact recovery lift `n = n' + M`, and non-degenerate 4-kangaroo collision
   species theorems:
   - tame-wild (`b₁ = 0, b₂ = ±1`): always non-degenerate,
   - opposite-sign wild-wild (`W₁` at `+Q'`, `W₂` at `-Q'`, `s₁ = s₂`): denominator
     `±2 ≠ 0` in `ZMod r` for every odd prime `r`, always non-degenerate,
   - same-offset opposite-orientation wild-wild (`b₁ = b₂ = 1, s₁ = -s₂`):
     denominator `±2 ≠ 0`, always non-degenerate,
   - same-offset same-orientation wild-wild (`b₁ = b₂, s₁ = s₂`): degenerate.
3. Exact AM-GM optimal mean-step minimization in `ℝ`:
   `E(β) = W / (k * β) + c * β ≥ 2 * √(c * W / k)` for all `β > 0`, with equality
   if and only if `β = √(W / (k * c))`, proving the exact `√2` negation-map
   factor reduction when doubling `k ↦ 2 * k`.

Strictly uses only standard Lean axioms (`propext`, `Classical.choice`, `Quot.sound`).
No `o(√r)` or wall-clock claims are made.
-/

namespace GalbraithRuprai

/-! ## Part 1: Negation equivalence classes & signed collision extraction -/

section SignedCollision

variable {r : ℕ} [Fact r.Prime]

/-- Sign tag `s ∈ {+1, -1}` selecting a representative from `{X, -X}`. -/
inductive Sign : Type
  | pos
  | neg
deriving DecidableEq

/-- Embedding of `Sign` into `ZMod r`. -/
def Sign.toZMod : Sign → ZMod r
  | .pos => 1
  | .neg => -1

lemma Sign.toZMod_ne_zero (s : Sign) : s.toZMod (r := r) ≠ 0 := by
  cases s
  · simp [Sign.toZMod]
  · simp [Sign.toZMod]

lemma Sign.toZMod_mul_self (s : Sign) : s.toZMod (r := r) * s.toZMod = 1 := by
  cases s <;> simp [Sign.toZMod]

lemma Sign.toZMod_eq_one_or_neg_one (s : Sign) :
    s.toZMod (r := r) = 1 ∨ s.toZMod (r := r) = -1 := by
  cases s
  · exact Or.inl rfl
  · exact Or.inr rfl

/-- Negation equivalence relation `X ~ Y ↔ X = Y ∨ X = -Y` modeling `{X, -X}`. -/
def NegEquiv {G : Type*} [AddCommGroup G] (X Y : G) : Prop :=
  X = Y ∨ X = -Y

theorem negEquiv_equivalence {G : Type*} [AddCommGroup G] :
    Equivalence (NegEquiv (G := G)) where
  refl X := Or.inl rfl
  symm := by
    intro X Y h
    rcases h with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr (neg_neg Y).symm
  trans := by
    intro X Y Z h1 h2
    rcases h1 with rfl | rfl <;> rcases h2 with rfl | rfl
    · exact Or.inl rfl
    · exact Or.inr rfl
    · exact Or.inr rfl
    · exact Or.inl (neg_neg Z)

/-- Signed trail state representing `s • (a • P + b • Q)`. -/
@[ext]
structure SignedTrail (r : ℕ) where
  s : Sign
  a : ZMod r
  b : ZMod r
deriving DecidableEq

/-- Unsigned evaluation `a • P + b • Q`. -/
def evalBase {G : Type*} [AddCommGroup G] (P Q : G) (a b : ZMod r) : G :=
  a.val • P + b.val • Q

/-- Signed evaluation `s • (a • P + b • Q)` via `ZMod r` scalar multiplication. -/
def evalSigned {G : Type*} [AddCommGroup G] (P Q : G) (t : SignedTrail r) : G :=
  (t.s.toZMod (r := r)).val • evalBase P Q t.a t.b

/-- Extracted discrete logarithm from a signed collision. -/
def extractSignedLog (t₁ t₂ : SignedTrail r) : ZMod r :=
  (t₁.s.toZMod (r := r) * t₁.a - t₂.s.toZMod (r := r) * t₂.a) *
    (t₂.s.toZMod (r := r) * t₂.b - t₁.s.toZMod (r := r) * t₁.b)⁻¹

private lemma zmod_val_nsmul_add {G : Type*} [AddCommGroup G] (P : G) (hP : r • P = 0)
    (x y : ZMod r) : (x + y).val • P = x.val • P + y.val • P := by
  rw [ZMod.val_add, ← add_nsmul]
  have hdiv : r * ((x.val + y.val) / r) + (x.val + y.val) % r = x.val + y.val :=
    Nat.div_add_mod (x.val + y.val) r
  conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hP, smul_zero, zero_add]

private lemma zmod_val_nsmul_mul {G : Type*} [AddCommGroup G] (P : G) (hP : r • P = 0)
    (x y : ZMod r) : (x * y).val • P = x.val • (y.val • P) := by
  rw [ZMod.val_mul, ← mul_nsmul, mul_comm y.val x.val]
  have hdiv : r * ((x.val * y.val) / r) + (x.val * y.val) % r = x.val * y.val :=
    Nat.div_add_mod (x.val * y.val) r
  conv_rhs => rw [← hdiv, add_nsmul, mul_nsmul, hP, smul_zero, zero_add]

private lemma zmod_val_nsmul_neg {G : Type*} [AddCommGroup G] (P : G) (hP : r • P = 0)
    (x : ZMod r) : (-x).val • P = -(x.val • P) := by
  have h := zmod_val_nsmul_add P hP (-x) x
  rw [neg_add_cancel, ZMod.val_zero, zero_nsmul] at h
  exact eq_neg_of_add_eq_zero_left h.symm

private lemma zmod_val_nsmul_eq_zero_iff {G : Type*} [AddCommGroup G] (P : G)
    (hP : r • P = 0) (hne : P ≠ 0) (x : ZMod r) : x.val • P = 0 ↔ x = 0 := by
  constructor
  · intro hx
    have hprime : r.Prime := Fact.out
    have hord_dvd : addOrderOf P ∣ r := addOrderOf_dvd_of_nsmul_eq_zero hP
    have hord_eq : addOrderOf P = r := by
      rcases hprime.eq_one_or_self_of_dvd _ hord_dvd with h1 | hr'
      · have hzero : 1 • P = 0 := h1 ▸ addOrderOf_nsmul_eq_zero P
        exact absurd (by simpa using hzero) hne
      · exact hr'
    have hdvd_ord : addOrderOf P ∣ x.val := addOrderOf_dvd_of_nsmul_eq_zero hx
    have hdvd : r ∣ x.val := hord_eq ▸ hdvd_ord
    exact (ZMod.val_eq_zero x).mp (Nat.eq_zero_of_dvd_of_lt hdvd x.val_lt)
  · rintro rfl
    simp

lemma zmod_val_nsmul_injective {G : Type*} [AddCommGroup G] (P : G)
    (hP : r • P = 0) (hne : P ≠ 0) {x y : ZMod r} (h : x.val • P = y.val • P) : x = y := by
  have hsub : (x - y).val • P = 0 := by
    have heq := zmod_val_nsmul_add P hP (x - y) y
    rw [sub_add_cancel, h] at heq
    exact add_right_cancel (by rw [zero_add]; exact heq.symm)
  exact sub_eq_zero.mp ((zmod_val_nsmul_eq_zero_iff P hP hne (x - y)).mp hsub)

/-- Relating `evalSigned` explicitly to `+X` and `-X`. -/
theorem evalSigned_eq_pos_or_neg {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hQ : r • Q = 0) (t : SignedTrail r) :
    (t.s = .pos → evalSigned P Q t = evalBase P Q t.a t.b) ∧
    (t.s = .neg → evalSigned P Q t = -evalBase P Q t.a t.b) := by
  have hord : r • evalBase P Q t.a t.b = 0 := by
    unfold evalBase
    rw [nsmul_add, smul_comm r t.a.val P, hP, smul_zero,
        smul_comm r t.b.val Q, hQ, smul_zero, add_zero]
  constructor
  · intro hs
    simp [evalSigned, hs, Sign.toZMod, ZMod.val_one]
  · intro hs
    rw [evalSigned, hs, Sign.toZMod]
    rw [zmod_val_nsmul_neg _ hord (1 : ZMod r), ZMod.val_one, one_nsmul]

/-- Two points collide in negation equivalence class `{X, -X}` iff there exist signs
    `s₁, s₂ ∈ {+1, -1}` equating their signed evaluations. -/
theorem negEquiv_iff_exists_signs {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hQ : r • Q = 0) (a₁ b₁ a₂ b₂ : ZMod r) :
    NegEquiv (evalBase P Q a₁ b₁) (evalBase P Q a₂ b₂) ↔
      ∃ s₁ s₂ : Sign, evalSigned P Q ⟨s₁, a₁, b₁⟩ = evalSigned P Q ⟨s₂, a₂, b₂⟩ := by
  constructor
  · rintro (heq | hneg)
    · refine ⟨.pos, .pos, ?_⟩
      rw [(evalSigned_eq_pos_or_neg P Q hP hQ ⟨.pos, a₁, b₁⟩).1 rfl,
          (evalSigned_eq_pos_or_neg P Q hP hQ ⟨.pos, a₂, b₂⟩).1 rfl, heq]
    · refine ⟨.pos, .neg, ?_⟩
      rw [(evalSigned_eq_pos_or_neg P Q hP hQ ⟨.pos, a₁, b₁⟩).1 rfl,
          (evalSigned_eq_pos_or_neg P Q hP hQ ⟨.neg, a₂, b₂⟩).2 rfl, hneg]
  · rintro ⟨s₁, s₂, heq⟩
    have h1 := evalSigned_eq_pos_or_neg P Q hP hQ ⟨s₁, a₁, b₁⟩
    have h2 := evalSigned_eq_pos_or_neg P Q hP hQ ⟨s₂, a₂, b₂⟩
    cases s₁ <;> cases s₂
    · rw [h1.1 rfl, h2.1 rfl] at heq; exact Or.inl heq
    · rw [h1.1 rfl, h2.2 rfl] at heq; exact Or.inr heq
    · rw [h1.2 rfl, h2.1 rfl] at heq
      exact Or.inr (neg_eq_iff_eq_neg.mp heq)
    · rw [h1.2 rfl, h2.2 rfl] at heq
      exact Or.inl (neg_injective heq)

/-- Expressing a signed trail as a single scalar multiple of `P` when `Q = n • P`. -/
theorem evalSigned_as_scalar {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (n : ZMod r) (hQn : Q = n.val • P) (t : SignedTrail r) :
    evalSigned P Q t = (t.s.toZMod (r := r) * t.a + t.s.toZMod (r := r) * t.b * n).val • P := by
  simp only [evalSigned, evalBase, hQn]
  rw [nsmul_add, ← zmod_val_nsmul_mul P hP, ← zmod_val_nsmul_mul P hP,
      ← zmod_val_nsmul_mul P hP, ← zmod_val_nsmul_add P hP]
  congr 2
  ring

/-- Linear congruence characterizing a signed collision in `ZMod r`. -/
theorem signed_collision_linear_eq {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : SignedTrail r) :
    evalSigned P Q t₁ = evalSigned P Q t₂ ↔
      (t₂.s.toZMod * t₂.b - t₁.s.toZMod * t₁.b) * n =
        t₁.s.toZMod * t₁.a - t₂.s.toZMod * t₂.a := by
  rw [evalSigned_as_scalar P Q hP n hQn t₁, evalSigned_as_scalar P Q hP n hQn t₂]
  constructor
  · intro h
    have hinj := zmod_val_nsmul_injective P hP hne h
    linear_combination -hinj
  · intro h
    congr 2
    linear_combination -h

/-- Main Galbraith-Pollard-Ruprai signed collision extraction theorem:
    `s₁ • (a₁•P + b₁•Q) = s₂ • (a₂•P + b₂•Q)` with `s₁*b₁ ≠ s₂*b₂` yields
    `n = (s₁*a₁ - s₂*a₂) * (s₂*b₂ - s₁*b₁)⁻¹` in `ZMod r`. -/
theorem signed_collision_extract {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : SignedTrail r)
    (hcoll : evalSigned P Q t₁ = evalSigned P Q t₂)
    (hb : t₁.s.toZMod * t₁.b ≠ t₂.s.toZMod * t₂.b) :
    n = extractSignedLog t₁ t₂ := by
  have hdiff := (signed_collision_linear_eq P Q hP hne n hQn t₁ t₂).mp hcoll
  have hsub_ne : t₂.s.toZMod * t₂.b - t₁.s.toZMod * t₁.b ≠ 0 :=
    sub_ne_zero.mpr (Ne.symm hb)
  unfold extractSignedLog
  field_simp [hsub_ne]
  linear_combination hdiff

/-- Direct group verification: `[extractSignedLog t₁ t₂]P = Q`. -/
theorem signed_collision_extract_satisfies {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : SignedTrail r)
    (hcoll : evalSigned P Q t₁ = evalSigned P Q t₂)
    (hb : t₁.s.toZMod * t₁.b ≠ t₂.s.toZMod * t₂.b) :
    (extractSignedLog t₁ t₂).val • P = Q := by
  rw [← signed_collision_extract P Q hP hne n hQn t₁ t₂ hcoll hb, hQn]

/-- Uniqueness of the recovered discrete logarithm in `ZMod r`. -/
theorem signed_collision_extract_unique {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : SignedTrail r)
    (hcoll : evalSigned P Q t₁ = evalSigned P Q t₂)
    (hb : t₁.s.toZMod * t₁.b ≠ t₂.s.toZMod * t₂.b) (x : ZMod r) (hx : x.val • P = Q) :
    x = extractSignedLog t₁ t₂ := by
  have hxn : x = n := zmod_val_nsmul_injective P hP hne (hx.trans hQn)
  rw [hxn]
  exact signed_collision_extract P Q hP hne n hQn t₁ t₂ hcoll hb

/-- Exact useless-collision characterization: `s₁*b₁ = s₂*b₂` iff every `x ∈ ZMod r`
    satisfies the signed collision congruence. -/
theorem signed_collision_useless_iff {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (n : ZMod r) (hQn : Q = n.val • P)
    (t₁ t₂ : SignedTrail r) (hcoll : evalSigned P Q t₁ = evalSigned P Q t₂) :
    t₁.s.toZMod * t₁.b = t₂.s.toZMod * t₂.b ↔
      ∀ x : ZMod r, (t₂.s.toZMod * t₂.b - t₁.s.toZMod * t₁.b) * x =
        t₁.s.toZMod * t₁.a - t₂.s.toZMod * t₂.a := by
  have hdiff := (signed_collision_linear_eq P Q hP hne n hQn t₁ t₂).mp hcoll
  constructor
  · intro hb x
    have hzero : t₁.s.toZMod * t₁.a - t₂.s.toZMod * t₂.a = 0 := by
      rw [← hdiff, hb, sub_self, zero_mul]
    rw [hb, sub_self, zero_mul, hzero]
  · intro hall
    have h0 := hall 0
    have h1 := hall 1
    simp only [mul_zero, mul_one] at h0 h1
    have : t₂.s.toZMod * t₂.b - t₁.s.toZMod * t₁.b = 0 := by rw [h1, ← h0]
    exact (sub_eq_zero.mp this).symm

end SignedCollision

/-! ## Part 2: Odd-prime non-degeneracy, interval centering, and 4-kangaroo collisions -/

section IntervalCenteringAndSpecies

variable {r : ℕ} [Fact r.Prime]

/-- For every odd prime `r`, `2 ≠ 0` in `ZMod r`. -/
theorem two_ne_zero_zmod_odd_prime (hodd : r ≠ 2) : (2 : ZMod r) ≠ 0 := by
  intro h2
  have hdvd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h2
  have hprime : r.Prime := Fact.out
  rcases Nat.prime_two.eq_one_or_self_of_dvd r hdvd with h1 | h2'
  · exact absurd h1 hprime.ne_one
  · exact hodd h2'

/-- For every odd prime `r`, `-2 ≠ 0` in `ZMod r`. -/
theorem neg_two_ne_zero_zmod_odd_prime (hodd : r ≠ 2) : (-2 : ZMod r) ≠ 0 :=
  neg_ne_zero.mpr (two_ne_zero_zmod_odd_prime hodd)

/-- Interval-centering shift over `ℤ`: mapping `n ∈ [0, 2M]` to `n' = n - M ∈ [-M, M]`
    and `Q' = Q - M • P`. -/
theorem interval_centering_shift {G : Type*} [AddCommGroup G] (P Q : G)
    (n M : ℤ) (hQn : Q = n • P) (hlo : 0 ≤ n) (hhi : n ≤ 2 * M) :
    let Q' := Q - M • P
    let n' := n - M
    Q' = n' • P ∧ -M ≤ n' ∧ n' ≤ M ∧ |n'| ≤ M ∧ n' + M = n := by
  intro Q' n'
  have hQ' : Q' = n' • P := by
    dsimp [Q', n']
    rw [hQn, sub_eq_add_neg, sub_eq_add_neg, add_zsmul, neg_zsmul]
  refine ⟨hQ', by omega, by omega, abs_le.mpr ⟨by omega, by omega⟩, by omega⟩

/-- Lifting a recovered centered discrete log `n'` mod `r` back to `Q = [n' + M]P`. -/
theorem centered_lift_satisfies {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (M n' : ZMod r)
    (hQ' : n'.val • P = Q - M.val • P) :
    (n' + M).val • P = Q := by
  rw [zmod_val_nsmul_add P hP, hQ', sub_add_cancel]

/-- Tame-wild signed collision (`b₁ = 0`, `b₂ = ±1`) is always non-degenerate. -/
theorem tame_wild_non_degenerate (s₁ s₂ : Sign) {b₂ : ZMod r}
    (hb₂ : b₂ = 1 ∨ b₂ = -1) :
    s₁.toZMod (r := r) * 0 ≠ s₂.toZMod * b₂ := by
  rw [mul_zero]
  refine Ne.symm (mul_ne_zero (Sign.toZMod_ne_zero s₂) ?_)
  rcases hb₂ with rfl | rfl <;> simp

/-- Opposite-sign wild-wild collision (`W₁` at `+Q'`, `W₂` at `-Q'`, same sign `s₁ = s₂`)
    has denominator `±2 ≠ 0` for every odd prime `r`, and extracts `n' = (a₁ - a₂) * (-2)⁻¹`
    uniquely. -/
theorem wild_wild_opposite_sign_extract {G : Type*} [AddCommGroup G] (P Q' : G)
    (hP : r • P = 0) (hne : P ≠ 0) (hodd : r ≠ 2)
    (n' : ZMod r) (hQn' : Q' = n'.val • P)
    (s : Sign) (a₁ a₂ : ZMod r)
    (hcoll : evalSigned P Q' ⟨s, a₁, 1⟩ = evalSigned P Q' ⟨s, a₂, -1⟩) :
    s.toZMod (r := r) * (1 : ZMod r) ≠ s.toZMod (r := r) * (-1 : ZMod r) ∧
    n' = (a₁ - a₂) * (-2 : ZMod r)⁻¹ ∧
    ((a₁ - a₂) * (-2 : ZMod r)⁻¹).val • P = Q' := by
  have h2ne : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod_odd_prime hodd
  have hs_ne : s.toZMod (r := r) ≠ 0 := Sign.toZMod_ne_zero s
  have hnondeg : s.toZMod (r := r) * (1 : ZMod r) ≠ s.toZMod (r := r) * (-1 : ZMod r) := by
    intro heq
    have hdiff : s.toZMod (r := r) * (2 : ZMod r) = 0 := by linear_combination heq
    exact mul_ne_zero hs_ne h2ne hdiff
  have hext : n' = extractSignedLog ⟨s, a₁, 1⟩ ⟨s, a₂, -1⟩ :=
    signed_collision_extract P Q' hP hne n' hQn' ⟨s, a₁, 1⟩ ⟨s, a₂, -1⟩ hcoll hnondeg
  have hsimp : extractSignedLog (r := r) ⟨s, a₁, 1⟩ ⟨s, a₂, -1⟩ =
      (a₁ - a₂) * (-2 : ZMod r)⁻¹ := by
    unfold extractSignedLog
    have hneg2 : (-2 : ZMod r) ≠ 0 := neg_ne_zero.mpr h2ne
    have hnum : s.toZMod * a₁ - s.toZMod * a₂ = s.toZMod * (a₁ - a₂) := by ring
    have hden : s.toZMod * (-1 : ZMod r) - s.toZMod * (1 : ZMod r) = s.toZMod * (-2) := by ring
    rw [hnum, hden, mul_inv_rev]
    field_simp [hs_ne, hneg2]
  rw [hsimp] at hext
  refine ⟨hnondeg, hext, ?_⟩
  rw [← hext, hQn']

/-- End-to-end centered wild-wild recovery: from `W₁` at `+Q'` and `W₂` at `-Q'`
    (where `Q' = Q - M • P`), recovering `n' = (a₁ - a₂) * (-2)⁻¹` immediately recovers
    the original target discrete log `n = n' + M` with `[n]P = Q`. -/
theorem centered_wild_wild_recovers_original {G : Type*} [AddCommGroup G] (P Q : G)
    (hP : r • P = 0) (hne : P ≠ 0) (hodd : r ≠ 2)
    (n M : ZMod r) (hQn : Q = n.val • P)
    (s : Sign) (a₁ a₂ : ZMod r)
    (hcoll : evalSigned P (Q - M.val • P) ⟨s, a₁, 1⟩ =
      evalSigned P (Q - M.val • P) ⟨s, a₂, -1⟩) :
    n = (a₁ - a₂) * (-2 : ZMod r)⁻¹ + M ∧
    ((a₁ - a₂) * (-2 : ZMod r)⁻¹ + M).val • P = Q := by
  have hQ' : Q - M.val • P = (n - M).val • P := by
    have h := zmod_val_nsmul_add P hP (n - M) M
    rw [sub_add_cancel, ← hQn] at h
    exact (eq_sub_of_add_eq h.symm).symm
  have hres :=
    wild_wild_opposite_sign_extract P (Q - M.val • P) hP hne hodd (n - M) hQ' s a₁ a₂ hcoll
  rcases hres with ⟨_, hext, hsat'⟩
  have hn_eq : n = (a₁ - a₂) * (-2 : ZMod r)⁻¹ + M := by
    linear_combination hext
  exact ⟨hn_eq, centered_lift_satisfies P Q hP M _ hsat'⟩

/-- Opposite-orientation wild-wild collision on the same offset (`b₁ = b₂ = 1, s₁ ≠ s₂`)
    also has denominator `±2 ≠ 0` and extracts `n' = -(a₁ + a₂) * 2⁻¹` uniquely. -/
theorem wild_wild_flipped_orientation_extract {G : Type*} [AddCommGroup G] (P Q' : G)
    (hP : r • P = 0) (hne : P ≠ 0) (hodd : r ≠ 2)
    (n' : ZMod r) (hQn' : Q' = n'.val • P)
    (s₁ s₂ : Sign) (hs_ne : s₁ ≠ s₂) (a₁ a₂ : ZMod r)
    (hcoll : evalSigned P Q' ⟨s₁, a₁, 1⟩ = evalSigned P Q' ⟨s₂, a₂, 1⟩) :
    s₁.toZMod (r := r) * (1 : ZMod r) ≠ s₂.toZMod (r := r) * (1 : ZMod r) ∧
    n' = -(a₁ + a₂) * (2 : ZMod r)⁻¹ := by
  have h2ne : (2 : ZMod r) ≠ 0 := two_ne_zero_zmod_odd_prime hodd
  have hs_rel : s₁.toZMod (r := r) = -s₂.toZMod := by
    cases s₁ <;> cases s₂
    · exact absurd rfl hs_ne
    · simp [Sign.toZMod]
    · simp [Sign.toZMod]
    · exact absurd rfl hs_ne
  have hs2_ne : s₂.toZMod (r := r) ≠ 0 := Sign.toZMod_ne_zero s₂
  have hnondeg : s₁.toZMod (r := r) * (1 : ZMod r) ≠ s₂.toZMod (r := r) * (1 : ZMod r) := by
    intro heq
    rw [hs_rel] at heq
    have hzero : s₂.toZMod (r := r) * (2 : ZMod r) = 0 := by linear_combination -heq
    exact mul_ne_zero hs2_ne h2ne hzero
  have hext := signed_collision_extract P Q' hP hne n' hQn' ⟨s₁, a₁, 1⟩ ⟨s₂, a₂, 1⟩ hcoll hnondeg
  refine ⟨hnondeg, ?_⟩
  rw [hext]
  unfold extractSignedLog
  rw [hs_rel]
  have hnum : -s₂.toZMod * a₁ - s₂.toZMod * a₂ = s₂.toZMod * (-(a₁ + a₂)) := by ring
  have hden : s₂.toZMod * (1 : ZMod r) - -s₂.toZMod * (1 : ZMod r) = s₂.toZMod * 2 := by ring
  rw [hnum, hden, mul_inv_rev]
  field_simp [hs2_ne, h2ne]

end IntervalCenteringAndSpecies

/-! ## Part 3: Exact AM-GM optimal mean-step minimization & `√2` reduction -/

section AMGMOptimization

/-- Expected total kangaroo steps `E(β) = W / (k * β) + c * β`. -/
noncomputable def expectedSteps (W k c β : ℝ) : ℝ := W / (k * β) + c * β

/-- Optimal mean jump step size `β* = √(W / (k * c))`. -/
noncomputable def optBeta (W k c : ℝ) : ℝ := Real.sqrt (W / (k * c))

/-- Exact AM-GM lower bound: for `W, k, c, β > 0`,
    `E(β) = W / (k * β) + c * β ≥ 2 * √(c * W / k)`. -/
theorem expectedSteps_ge_amgm (W k c β : ℝ)
    (hW : 0 < W) (hk : 0 < k) (hc : 0 < c) (hβ : 0 < β) :
    2 * Real.sqrt (c * W / k) ≤ expectedSteps W k c β := by
  unfold expectedSteps
  set u : ℝ := Real.sqrt (W / (k * β))
  set v : ℝ := Real.sqrt (c * β)
  have hu_sq : u ^ 2 = W / (k * β) := Real.sq_sqrt (by positivity)
  have hv_sq : v ^ 2 = c * β := Real.sq_sqrt (by positivity)
  have huv : u * v = Real.sqrt (c * W / k) := by
    dsimp [u, v]
    rw [← Real.sqrt_mul (by positivity)]
    congr 1
    field_simp [ne_of_gt hk, ne_of_gt hβ]
  have hsq_nn : 0 ≤ (u - v) ^ 2 := sq_nonneg (u - v)
  nlinarith

/-- Exact attainment at `β* = √(W / (k * c))`:
    `E(β*) = 2 * √(c * W / k)`. -/
theorem expectedSteps_eq_amgm_at_opt (W k c : ℝ)
    (hW : 0 < W) (hk : 0 < k) (hc : 0 < c) :
    expectedSteps W k c (optBeta W k c) = 2 * Real.sqrt (c * W / k) := by
  unfold expectedSteps optBeta
  set βstar : ℝ := Real.sqrt (W / (k * c))
  have hβ_pos : 0 < βstar := Real.sqrt_pos.mpr (by positivity)
  have hβ_sq : βstar ^ 2 = W / (k * c) := Real.sq_sqrt (by positivity)
  have hterm1 : W / (k * βstar) = c * βstar := by
    field_simp [ne_of_gt hk, ne_of_gt hβ_pos]
    have hmul : k * c * βstar ^ 2 = W := by
      rw [hβ_sq]
      field_simp [ne_of_gt hk, ne_of_gt hc]
    nlinarith
  have hterm2 : c * βstar = Real.sqrt (c * W / k) := by
    have hnn1 : 0 ≤ c * βstar := by positivity
    have hnn2 : 0 ≤ Real.sqrt (c * W / k) := Real.sqrt_nonneg _
    have hsq_eq : (c * βstar) ^ 2 = (Real.sqrt (c * W / k)) ^ 2 := by
      rw [mul_pow, hβ_sq, Real.sq_sqrt (by positivity)]
      field_simp [ne_of_gt hk, ne_of_gt hc]
    nlinarith
  rw [hterm1, hterm2]
  ring

/-- Unique minimizer characterization: `E(β) = 2 * √(c * W / k) ↔ β = √(W / (k * c))`. -/
theorem expectedSteps_eq_amgm_iff (W k c β : ℝ)
    (hW : 0 < W) (hk : 0 < k) (hc : 0 < c) (hβ : 0 < β) :
    expectedSteps W k c β = 2 * Real.sqrt (c * W / k) ↔ β = optBeta W k c := by
  constructor
  · intro heq
    unfold expectedSteps at heq
    set u : ℝ := Real.sqrt (W / (k * β))
    set v : ℝ := Real.sqrt (c * β)
    have hu_sq : u ^ 2 = W / (k * β) := Real.sq_sqrt (by positivity)
    have hv_sq : v ^ 2 = c * β := Real.sq_sqrt (by positivity)
    have huv : u * v = Real.sqrt (c * W / k) := by
      dsimp [u, v]
      rw [← Real.sqrt_mul (by positivity)]
      congr 1
      field_simp [ne_of_gt hk, ne_of_gt hβ]
    have hsq0 : (u - v) ^ 2 = 0 := by nlinarith
    have huv_eq : u = v := sub_eq_zero.mp (sq_eq_zero_iff.mp hsq0)
    have hsq_eq : W / (k * β) = c * β := by rw [← hu_sq, ← hv_sq, huv_eq]
    have hβ_sq : β ^ 2 = W / (k * c) := by
      field_simp [ne_of_gt hk, ne_of_gt hc, ne_of_gt hβ] at hsq_eq ⊢
      linarith
    unfold optBeta
    have hopt_nn : 0 ≤ Real.sqrt (W / (k * c)) := Real.sqrt_nonneg _
    have hopt_sq : (Real.sqrt (W / (k * c))) ^ 2 = β ^ 2 := by
      rw [Real.sq_sqrt (by positivity), hβ_sq]
    nlinarith
  · rintro rfl
    exact expectedSteps_eq_amgm_at_opt W k c hW hk hc

/-- Exact `√2` negation-map factor reduction: doubling effective collision density
    `k ↦ 2 * k` multiplies the optimal expected step count by `1 / √2`. -/
theorem negation_map_sqrt_two_reduction (W k c : ℝ)
    (hW : 0 < W) (hk : 0 < k) (hc : 0 < c) :
    expectedSteps W (2 * k) c (optBeta W (2 * k) c) =
      expectedSteps W k c (optBeta W k c) / Real.sqrt 2 := by
  rw [expectedSteps_eq_amgm_at_opt W (2 * k) c hW (by linarith) hc,
      expectedSteps_eq_amgm_at_opt W k c hW hk hc]
  have hrew : c * W / (2 * k) = (c * W / k) / 2 := by ring
  rw [hrew, Real.sqrt_div (by positivity) 2]
  ring

/-- Concrete ratio form: `E*(W, 2k, c) / E*(W, k, c) = 1 / √2`. -/
theorem negation_map_ratio_inv_sqrt_two (W k c : ℝ)
    (hW : 0 < W) (hk : 0 < k) (hc : 0 < c) :
    expectedSteps W (2 * k) c (optBeta W (2 * k) c) /
      expectedSteps W k c (optBeta W k c) = 1 / Real.sqrt 2 := by
  rw [negation_map_sqrt_two_reduction W k c hW hk hc]
  have hpos : 0 < expectedSteps W k c (optBeta W k c) := by
    rw [expectedSteps_eq_amgm_at_opt W k c hW hk hc]
    positivity
  field_simp [ne_of_gt hpos]

end AMGMOptimization

end GalbraithRuprai
