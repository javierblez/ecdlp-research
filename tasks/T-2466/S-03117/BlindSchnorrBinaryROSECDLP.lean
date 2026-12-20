import Mathlib

/-!
# T-2466: Blind Schnorr Perfect Blindness & EUROCRYPT 2021 Binary ROS Attack in Lean 4

Standalone Lean 4 + Mathlib formalization over any prime-order elliptic-curve group
`[AddCommGroup G]` with generator `P : G` satisfying `r • P = 0` and `P ≠ 0` (prime `r`):

1. **Prime-order group arithmetic**: `ZMod r` scalar multiplication `ecMul`, algebraic laws,
   trivial kernel (`ecMul_eq_zero_iff`), injectivity (`ecMul_injective`), and prime-order linear
   inversion (`ecMul_solve_of_ord`, explicitly requiring `r • Q = 0`).
2. **Blind Schnorr completeness & exact zero-distance perfect blindness**:
   - Verification `schnorrVerify P Q R c s : ecMul s P = R + ecMul c Q`, blinding relation
     `blindLinks` (`R' = R + [α]P + [β]Q`, `c = c' + β`, `s' = s + α`), and completeness
     (`blind_schnorr_completeness`).
   - Exact existence & uniqueness characterization `blind_linking_iff`: for ANY valid signer
     transcript `(R, c, s)` and ANY valid unblinded signature `(R', c', s')`,
     `blindLinks ... α β ↔ (α, β) = (s' - s, c - c')`.
   - Exact singleton fiber (`blind_linking_fiber_card_eq_one`), exact uniform linking probability
     `1 / r^2` (`blind_linking_prob_eq_inv_r_sq`), and exact zero-distance perfect blindness
     (`blind_exact_zero_distance_anonymity`).
3. **Algebraic ROS reduction (`l` sessions → `l + 1` valid signatures)**:
   - `ros_algebraic_reduction`: any linear relation `∑ ρ_j * c_j = c*` across `l` valid sessions
     produces a valid `(l+1)`-th Schnorr signature `(∑ [ρ_j]R_j, c*, ∑ ρ_j * s_j)` without knowing `x`.
4. **Exact binary decomposition & EUROCRYPT 2021 Benhamouda-Lepoint-Loss-Orrù-Raykova
   polynomial-time binary ROS solver (`O(log r)` sessions)**:
   - `binary_decomp_nat` (`n < 2^l → n = ∑ (testBit n j) * 2^j`) and `binary_decomp_zmod`
     (`r ≤ 2^l → t = ∑ (testBit t.val j) * 2^j` in `ZMod r`).
   - `binary_ros_linear_identity` & `binary_ros_solver_exact`: with weights
     `ρ_j = 2^j * (c1_j - c0_j)⁻¹`, offset `off = ∑ ρ_j * c0_j`, and adaptive bit-chosen
     challenges `c_j = if (c* - off).val.testBit j then c1_j else c0_j`, proves exact
     `∑ ρ_j * c_j = c*` for ANY target `c* : ZMod r` whenever `r ≤ 2^l`.
   - `blind_schnorr_binary_ros_end_to_end`: end-to-end concurrent Blind Schnorr break turning `l`
     sessions into a forged `(l+1)`-th valid signature on arbitrary hash-oracle challenge `c*`.
   - Exact union-bound collision-failure probability `≤ l / r` (`binary_ros_slot_bad_card_mul`,
     `binary_ros_collision_card_mul_le`, `binary_ros_collision_prob_le_l_div_r`).
   - Single-session two-transcript ECDLP rewinding contrast (`single_session_two_transcript_ecdlp`).

Strictly standard axioms only (`propext`, `Classical.choice`, `Quot.sound`); zero `sorry`.
-/

namespace BlindSchnorrBinaryROSECDLP

open Finset
open scoped Classical

/-! ## 1. Prime-Order Group Arithmetic over `[AddCommGroup G]` -/

section PrimeOrderGroup

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- Scalar multiplication by `a : ZMod r` in an additive group `G`, defined as `a.val • Q`. -/
def ecMul (a : ZMod r) (Q : G) : G :=
  a.val • Q

theorem ecMul_zero (Q : G) : ecMul (0 : ZMod r) Q = 0 := by
  unfold ecMul
  rw [ZMod.val_zero, zero_nsmul]

theorem ecMul_one (Q : G) : ecMul (1 : ZMod r) Q = Q := by
  have hr : 1 < r := (Fact.out : Nat.Prime r).one_lt
  unfold ecMul
  rw [ZMod.val_one_eq_one_mod, Nat.mod_eq_of_lt hr, one_nsmul]

omit [Fact (Nat.Prime r)] in
theorem nsmul_mod_eq (Q : G) (hord : r • Q = 0) (m : ℕ) : (m % r) • Q = m • Q := by
  conv_rhs => rw [← Nat.div_add_mod m r]
  rw [add_nsmul, mul_nsmul, hord, nsmul_zero, zero_add]

theorem ecMul_add (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a + b) Q = ecMul a Q + ecMul b Q := by
  unfold ecMul
  rw [ZMod.val_add, nsmul_mod_eq Q hord (a.val + b.val), add_nsmul]

theorem ecMul_mul (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a * b) Q = ecMul a (ecMul b Q) := by
  unfold ecMul
  rw [ZMod.val_mul, nsmul_mod_eq Q hord (a.val * b.val), mul_comm a.val b.val, mul_nsmul]

theorem ecMul_neg (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    ecMul (-a) Q = -(ecMul a Q) := by
  apply eq_neg_of_add_eq_zero_left
  rw [← ecMul_add Q hord (-a) a, neg_add_cancel, ecMul_zero]

theorem ecMul_sub (Q : G) (hord : r • Q = 0) (a b : ZMod r) :
    ecMul (a - b) Q = ecMul a Q - ecMul b Q := by
  rw [sub_eq_add_neg, ecMul_add Q hord a (-b), ecMul_neg Q hord b, ← sub_eq_add_neg]

omit [Fact (Nat.Prime r)] in
theorem ecMul_add_point (a : ZMod r) (A B : G) :
    ecMul a (A + B) = ecMul a A + ecMul a B :=
  smul_add a.val A B

theorem ecMul_sum {ι : Type*} (s : Finset ι) (Q : G) (hord : r • Q = 0) (f : ι → ZMod r) :
    ecMul (∑ i ∈ s, f i) Q = ∑ i ∈ s, ecMul (f i) Q := by
  induction s using Finset.induction_on with
  | empty => simp [ecMul_zero]
  | insert a s ha ih =>
    rw [Finset.sum_insert ha, Finset.sum_insert ha, ecMul_add Q hord, ih]

omit [Fact (Nat.Prime r)] in
theorem ord_ecMul (Q : G) (hord : r • Q = 0) (a : ZMod r) :
    r • ecMul a Q = 0 := by
  unfold ecMul
  rw [← mul_nsmul, mul_comm a.val r, mul_nsmul, hord, nsmul_zero]

theorem ecMul_eq_zero_iff (P : G) (hord : r • P = 0) (hP : P ≠ 0) (a : ZMod r) :
    ecMul a P = 0 ↔ a = 0 := by
  constructor
  · intro ha
    by_contra hne
    have h1 : ecMul (1 : ZMod r) P = 0 := by
      rw [← inv_mul_cancel₀ hne, ecMul_mul P hord a⁻¹ a, ha]
      unfold ecMul
      exact nsmul_zero _
    rw [ecMul_one] at h1
    exact hP h1
  · intro ha
    rw [ha, ecMul_zero]

theorem ecMul_injective (P : G) (hord : r • P = 0) (hP : P ≠ 0) :
    Function.Injective (fun a : ZMod r => ecMul a P) := by
  intro a b hab
  dsimp only at hab
  have hsub : ecMul (a - b) P = 0 := by
    rw [ecMul_sub P hord, hab, sub_self]
  exact sub_eq_zero.mp ((ecMul_eq_zero_iff P hord hP (a - b)).mp hsub)

theorem ecMul_solve_of_ord (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c d : ZMod r) (hd : d ≠ 0) (heq : ecMul d Q = ecMul c P) :
    ecMul (c / d) P = Q := by
  have h1 : ecMul d⁻¹ (ecMul d Q) = ecMul d⁻¹ (ecMul c P) := congrArg (ecMul d⁻¹) heq
  rw [← ecMul_mul Q hordQ, inv_mul_cancel₀ hd, ecMul_one] at h1
  rw [← ecMul_mul P hordP, mul_comm d⁻¹ c, ← div_eq_mul_inv] at h1
  exact h1.symm

end PrimeOrderGroup

/-! ## 2. Blind Schnorr Completeness & Exact Zero-Distance Perfect Blindness -/

section BlindSchnorrPerfectBlindness

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Schnorr verification predicate**: `[s]P = R + [c]Q`. -/
def schnorrVerify (P Q R : G) (c s : ZMod r) : Prop :=
  ecMul s P = R + ecMul c Q

/-- **Blind Schnorr linking relation**: blinding pair `(α, β)` links signer transcript `(R, c, s)`
to unblinded signature `(R', c', s')` via `R' = R + [α]P + [β]Q`, `c = c' + β`, `s' = s + α`. -/
def blindLinks (P Q R R' : G) (c s c' s' α β : ZMod r) : Prop :=
  R' = R + ecMul α P + ecMul β Q ∧ c = c' + β ∧ s' = s + α

/-- **Blind Schnorr completeness**: any valid signer transcript `(R, c, s)` blinded by `(α, β)`
yields a valid unblinded Schnorr signature `(R + [α]P + [β]Q, c', s + α)` with `c = c' + β`. -/
theorem blind_schnorr_completeness (P Q R : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c s c' α β : ZMod r)
    (hv : schnorrVerify P Q R c s) (hc : c = c' + β) :
    schnorrVerify P Q (R + ecMul α P + ecMul β Q) c' (s + α) := by
  unfold schnorrVerify at *
  rw [ecMul_add P hordP, hv, hc, ecMul_add Q hordQ]
  abel

/-- **Existence & uniqueness of the linking blinding pair**: for ANY valid signer transcript
`(R, c, s)` and ANY valid unblinded signature `(R', c', s')`, a blinding pair `(α, β)` links
them **if and only if** `(α, β) = (s' - s, c - c')`. -/
theorem blind_linking_iff (P Q R R' : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c s c' s' α β : ZMod r)
    (hv : schnorrVerify P Q R c s) (hv' : schnorrVerify P Q R' c' s') :
    blindLinks P Q R R' c s c' s' α β ↔ (α, β) = (s' - s, c - c') := by
  constructor
  · intro h
    rcases h with ⟨_, hc, hs⟩
    apply Prod.ext
    · linear_combination -hs
    · linear_combination -hc
  · intro heq
    have hα : α = s' - s := congrArg Prod.fst heq
    have hβ : β = c - c' := congrArg Prod.snd heq
    subst hα; subst hβ
    refine ⟨?_, by ring, by ring⟩
    unfold schnorrVerify at hv hv'
    rw [ecMul_sub P hordP, ecMul_sub Q hordQ]
    calc R' = ecMul s' P - ecMul c' Q := by rw [hv']; abel
      _ = (ecMul s P - ecMul c Q) + (ecMul s' P - ecMul s P) + (ecMul c Q - ecMul c' Q) := by abel
      _ = R + (ecMul s' P - ecMul s P) + (ecMul c Q - ecMul c' Q) := by rw [hv]; abel

/-- **Exact singleton fiber**: the set of blinding pairs `(α, β) ∈ (ZMod r) × (ZMod r)` linking
any valid signer transcript `(R, c, s)` to any valid unblinded signature `(R', c', s')` equals
the singleton `{(s' - s, c - c')}` and has cardinality **exact `1`**. -/
theorem blind_linking_fiber_eq_singleton (P Q R R' : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c s c' s' : ZMod r)
    (hv : schnorrVerify P Q R c s) (hv' : schnorrVerify P Q R' c' s') :
    Finset.univ.filter (fun p : ZMod r × ZMod r => blindLinks P Q R R' c s c' s' p.1 p.2) =
      {(s' - s, c - c')} := by
  ext ⟨α, β⟩
  simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton]
  exact blind_linking_iff P Q R R' hordP hordQ c s c' s' α β hv hv'

theorem blind_linking_fiber_card_eq_one (P Q R R' : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c s c' s' : ZMod r)
    (hv : schnorrVerify P Q R c s) (hv' : schnorrVerify P Q R' c' s') :
    (Finset.univ.filter (fun p : ZMod r × ZMod r =>
      blindLinks P Q R R' c s c' s' p.1 p.2)).card = 1 := by
  rw [blind_linking_fiber_eq_singleton P Q R R' hordP hordQ c s c' s' hv hv',
      Finset.card_singleton]

/-- Exact uniform linking probability equals `1 / r^2`, completely independent of `(R, c, s)`. -/
theorem blind_linking_prob_eq_inv_r_sq (P Q R R' : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c s c' s' : ZMod r)
    (hv : schnorrVerify P Q R c s) (hv' : schnorrVerify P Q R' c' s') :
    ((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        blindLinks P Q R R' c s c' s' p.1 p.2)).card : ℚ) /
      (Fintype.card (ZMod r × ZMod r) : ℚ) =
    1 / ((r : ℚ) ^ 2) := by
  rw [blind_linking_fiber_card_eq_one P Q R R' hordP hordQ c s c' s' hv hv',
      Fintype.card_prod, ZMod.card]
  push_cast
  ring

/-- **Exact zero-distance perfect blindness**: for ANY two valid signer transcripts
`(R₁, c₁, s₁)` and `(R₂, c₂, s₂)` and ANY valid unblinded signature `(R', c', s')`, the exact
rational statistical difference between their linking probabilities is identically `0`. -/
theorem blind_exact_zero_distance_anonymity (P Q R₁ R₂ R' : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c₁ s₁ c₂ s₂ c' s' : ZMod r)
    (hv₁ : schnorrVerify P Q R₁ c₁ s₁) (hv₂ : schnorrVerify P Q R₂ c₂ s₂)
    (hv' : schnorrVerify P Q R' c' s') :
    |(((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        blindLinks P Q R₁ R' c₁ s₁ c' s' p.1 p.2)).card : ℚ) /
        (Fintype.card (ZMod r × ZMod r) : ℚ)) -
     (((Finset.univ.filter (fun p : ZMod r × ZMod r =>
        blindLinks P Q R₂ R' c₂ s₂ c' s' p.1 p.2)).card : ℚ) /
        (Fintype.card (ZMod r × ZMod r) : ℚ))| = 0 := by
  rw [blind_linking_prob_eq_inv_r_sq P Q R₁ R' hordP hordQ c₁ s₁ c' s' hv₁ hv',
      blind_linking_prob_eq_inv_r_sq P Q R₂ R' hordP hordQ c₂ s₂ c' s' hv₂ hv',
      sub_self, abs_zero]

end BlindSchnorrPerfectBlindness

/-! ## 3. Algebraic ROS Reduction (`l` Sessions → `l + 1` Valid Signatures) -/

section AlgebraicROSReduction

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Algebraic ROS reduction**: given `l` valid concurrent Schnorr signing sessions
`(R_j, c_j, s_j)` and linear weights `ρ : Fin l → ZMod r` solving `∑ ρ_j * c_j = c*`, the
linearly combined `(l+1)`-th tuple `(R* = ∑ [ρ_j]R_j, c*, s* = ∑ ρ_j * s_j)` is a valid
Schnorr signature under `Q`, obtained without knowing the secret key `x`. -/
theorem ros_algebraic_reduction {l : ℕ} (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (R : Fin l → G) (c s ρ : Fin l → ZMod r) (c_star : ZMod r)
    (hsess : ∀ j : Fin l, schnorrVerify P Q (R j) (c j) (s j))
    (hros : ∑ j : Fin l, ρ j * c j = c_star) :
    schnorrVerify P Q (∑ j : Fin l, ecMul (ρ j) (R j)) c_star (∑ j : Fin l, ρ j * s j) := by
  unfold schnorrVerify at *
  rw [ecMul_sum Finset.univ P hordP]
  have hterm : ∀ j : Fin l,
      ecMul (ρ j * s j) P = ecMul (ρ j) (R j) + ecMul (ρ j * c j) Q := by
    intro j
    rw [ecMul_mul P hordP, hsess j, ecMul_add_point, ← ecMul_mul Q hordQ]
  simp_rw [hterm]
  rw [Finset.sum_add_distrib, ← ecMul_sum Finset.univ Q hordQ, hros]

/-- End-to-end `l -> l + 1` signature count packaging: all `l` session transcripts verify AND
the `(l+1)`-th ROS-forged tuple verifies under `Q`. -/
theorem ros_l_plus_one_signatures {l : ℕ} (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (R : Fin l → G) (c s ρ : Fin l → ZMod r) (c_star : ZMod r)
    (hsess : ∀ j : Fin l, schnorrVerify P Q (R j) (c j) (s j))
    (hros : ∑ j : Fin l, ρ j * c j = c_star) :
    (∀ j : Fin l, schnorrVerify P Q (R j) (c j) (s j)) ∧
    schnorrVerify P Q (∑ j : Fin l, ecMul (ρ j) (R j)) c_star (∑ j : Fin l, ρ j * s j) :=
  ⟨hsess, ros_algebraic_reduction P Q hordP hordQ R c s ρ c_star hsess hros⟩

end AlgebraicROSReduction

/-! ## 4. Binary Decomposition, EUROCRYPT 2021 Binary ROS Solver, Collision Bound `≤ l / r`, & ECDLP Contrast -/

section BinaryROSSolver

variable {r : ℕ} [Fact (Nat.Prime r)]
variable {G : Type*} [AddCommGroup G]

/-- **Exact binary decomposition over `Finset.range l`**: for any `n < 2 ^ l`,
`n = ∑ j ∈ range l, (if n.testBit j then 1 else 0) * 2 ^ j`. -/
theorem binary_decomp_range (l : ℕ) : ∀ n : ℕ, n < 2 ^ l →
    n = ∑ j ∈ Finset.range l, (if n.testBit j then 1 else 0) * 2 ^ j := by
  induction l with
  | zero =>
    intro n hn
    have h0 : n = 0 := by omega
    subst h0
    simp
  | succ l ih =>
    intro n hn
    have hdiv : n / 2 < 2 ^ l := by
      have hpow : 2 ^ (l + 1) = 2 ^ l * 2 := Nat.pow_succ 2 l
      omega
    have hrec := ih (n / 2) hdiv
    have hmod : n % 2 = if n.testBit 0 then 1 else 0 := by
      rw [Nat.testBit_zero]
      by_cases h1 : n % 2 = 1
      · simp [h1]
      · have h0 : n % 2 = 0 := by omega
        simp [h0]
    have hterm : ∀ j ∈ Finset.range l,
        2 * ((if (n / 2).testBit j then 1 else 0) * 2 ^ j) =
        (if n.testBit (j + 1) then 1 else 0) * 2 ^ (j + 1) := by
      intro j _
      rw [Nat.testBit_div_two]
      ring
    have hbin : n = 2 * (n / 2) + n % 2 := (Nat.div_add_mod n 2).symm
    conv_lhs => rw [hbin, hmod, hrec]
    rw [Finset.sum_range_succ', Finset.mul_sum, Finset.sum_congr rfl hterm]
    ring

/-- **Exact binary decomposition over `Fin l`**. -/
theorem binary_decomp_fin (l n : ℕ) (hn : n < 2 ^ l) :
    n = ∑ j : Fin l, (if n.testBit j.1 then 1 else 0) * 2 ^ j.1 := by
  rw [Fin.sum_univ_eq_sum_range (fun j => (if n.testBit j then 1 else 0) * 2 ^ j) l]
  exact binary_decomp_range l n hn

/-- **Exact `ZMod r` binary decomposition** whenever `r ≤ 2 ^ l` (i.e. `l ≥ ⌈log₂ r⌉`). -/
theorem binary_decomp_zmod (l : ℕ) (hl : r ≤ 2 ^ l) (t : ZMod r) :
    (∑ j : Fin l, (if t.val.testBit j.1 then (1 : ZMod r) else 0) * (2 : ZMod r) ^ j.1) = t := by
  have hlt : t.val < 2 ^ l := lt_of_lt_of_le (ZMod.val_lt t) hl
  have hnat := binary_decomp_fin l t.val hlt
  have hcast : (t.val : ZMod r) =
      ((∑ j : Fin l, (if t.val.testBit j.1 then 1 else 0) * 2 ^ j.1 : ℕ) : ZMod r) :=
    congrArg (Nat.cast : ℕ → ZMod r) hnat
  rw [ZMod.natCast_zmod_val, Nat.cast_sum] at hcast
  conv_rhs => rw [hcast]
  refine Finset.sum_congr rfl ?_
  intro j _
  cases hb : t.val.testBit j.1
  · simp
  · simp

/-- **EUROCRYPT 2021 Binary ROS Linear Identity**:
with weights `ρ j = 2^j * (c1 j - c0 j)⁻¹` (`c0 j ≠ c1 j`) and offset `off = ∑ ρ j * c0 j`,
choosing `c j = if b j then c1 j else c0 j` for ANY bit vector `b : Fin l → Bool` yields
`∑ ρ j * c j = (∑ (if b j then 1 else 0) * 2^j) + off`. -/
theorem binary_ros_linear_identity {l : ℕ} (c0 c1 : Fin l → ZMod r)
    (hdiff : ∀ j : Fin l, c0 j ≠ c1 j) (b : Fin l → Bool) :
    let ρ : Fin l → ZMod r := fun j => (2 : ZMod r) ^ j.1 * (c1 j - c0 j)⁻¹
    let off : ZMod r := ∑ j : Fin l, ρ j * c0 j
    let c : Fin l → ZMod r := fun j => if b j then c1 j else c0 j
    ∑ j : Fin l, ρ j * c j =
      (∑ j : Fin l, (if b j then (1 : ZMod r) else 0) * (2 : ZMod r) ^ j.1) + off := by
  intro ρ off c
  have hterm : ∀ j : Fin l,
      ρ j * c j = (if b j then (1 : ZMod r) else 0) * (2 : ZMod r) ^ j.1 + ρ j * c0 j := by
    intro j
    have hnz : c1 j - c0 j ≠ 0 := sub_ne_zero.mpr (hdiff j).symm
    dsimp only [ρ, c]
    cases hb : b j
    · simp
    · simp only [ite_true, one_mul]
      have hsplit : (2 : ZMod r) ^ j.1 * (c1 j - c0 j)⁻¹ * c1 j -
          (2 : ZMod r) ^ j.1 * (c1 j - c0 j)⁻¹ * c0 j = (2 : ZMod r) ^ j.1 := by
        calc (2 : ZMod r) ^ j.1 * (c1 j - c0 j)⁻¹ * c1 j -
              (2 : ZMod r) ^ j.1 * (c1 j - c0 j)⁻¹ * c0 j
            = (2 : ZMod r) ^ j.1 * ((c1 j - c0 j)⁻¹ * (c1 j - c0 j)) := by ring
          _ = (2 : ZMod r) ^ j.1 * 1 := by rw [inv_mul_cancel₀ hnz]
          _ = (2 : ZMod r) ^ j.1 := mul_one _
      linear_combination hsplit
  simp_rw [hterm]
  rw [Finset.sum_add_distrib]

/-- **Benhamouda-Lepoint-Loss-Orrù-Raykova (EUROCRYPT 2021) Polynomial-Time Binary ROS Solver**:
for ANY `l` with `r ≤ 2 ^ l` (`l ≥ ⌈log₂ r⌉`), ANY non-colliding challenge pairs `c0 j ≠ c1 j`,
and ANY target challenge `c_star : ZMod r`, setting adaptive bits
`b j := (c_star - off).val.testBit j.1` and `c j := if b j then c1 j else c0 j` solves the ROS
equation `∑ ρ j * c j = c_star` identically. -/
theorem binary_ros_solver_exact {l : ℕ} (hl : r ≤ 2 ^ l)
    (c0 c1 : Fin l → ZMod r) (hdiff : ∀ j : Fin l, c0 j ≠ c1 j) (c_star : ZMod r) :
    let ρ : Fin l → ZMod r := fun j => (2 : ZMod r) ^ j.1 * (c1 j - c0 j)⁻¹
    let off : ZMod r := ∑ j : Fin l, ρ j * c0 j
    let b : Fin l → Bool := fun j => (c_star - off).val.testBit j.1
    let c : Fin l → ZMod r := fun j => if b j then c1 j else c0 j
    ∑ j : Fin l, ρ j * c j = c_star := by
  intro ρ off b c
  rw [binary_ros_linear_identity c0 c1 hdiff b]
  have hdec := binary_decomp_zmod l hl (c_star - off)
  change (∑ j : Fin l, (if (c_star - off).val.testBit j.1 then (1 : ZMod r) else 0) *
    (2 : ZMod r) ^ j.1) + off = c_star
  rw [hdec]
  ring

/-- **End-to-End Concurrent Blind Schnorr Break (`l = ⌈log₂ r⌉` sessions → `l + 1` signatures)**:
given `l` concurrent signer nonces `R_j`, non-colliding challenge pairs `c0 j ≠ c1 j`, an
arbitrary hash-oracle target `c_star : ZMod r` computed AFTER fixing `R* = ∑ [ρ_j]R_j`, and
the `l` honest signer responses `s_j` on the adaptively bit-selected challenges `c_j`, the
forged `(l+1)`-th signature `(R*, c_star, ∑ ρ_j * s_j)` verifies under `Q`. -/
theorem blind_schnorr_binary_ros_end_to_end {l : ℕ} (hl : r ≤ 2 ^ l)
    (P Q : G) (hordP : r • P = 0) (hordQ : r • Q = 0)
    (R : Fin l → G) (c0 c1 : Fin l → ZMod r) (hdiff : ∀ j : Fin l, c0 j ≠ c1 j)
    (c_star : ZMod r) (s : Fin l → ZMod r)
    (hsess : ∀ j : Fin l,
      let ρ : Fin l → ZMod r := fun i => (2 : ZMod r) ^ i.1 * (c1 i - c0 i)⁻¹
      let off : ZMod r := ∑ i : Fin l, ρ i * c0 i
      let c : Fin l → ZMod r := fun i => if (c_star - off).val.testBit i.1 then c1 i else c0 i
      schnorrVerify P Q (R j) (c j) (s j)) :
    let ρ : Fin l → ZMod r := fun j => (2 : ZMod r) ^ j.1 * (c1 j - c0 j)⁻¹
    schnorrVerify P Q (∑ j : Fin l, ecMul (ρ j) (R j)) c_star (∑ j : Fin l, ρ j * s j) := by
  intro ρ
  let off : ZMod r := ∑ i : Fin l, ρ i * c0 i
  let c : Fin l → ZMod r := fun i => if (c_star - off).val.testBit i.1 then c1 i else c0 i
  have hros : ∑ j : Fin l, ρ j * c j = c_star := binary_ros_solver_exact hl c0 c1 hdiff c_star
  exact ros_algebraic_reduction P Q hordP hordQ R c s ρ c_star hsess hros

/-- Challenge-pair space `(c0, c1) ∈ (Fin l → ZMod r) × (Fin l → ZMod r)`. -/
abbrev ROSPairSpace (r l : ℕ) := (Fin l → ZMod r) × (Fin l → ZMod r)

/-- Single-slot collision cardinality identity: `|{c | c0 k = c1 k}| * r = |ROSPairSpace r l|`. -/
theorem binary_ros_slot_bad_card_mul {l : ℕ} (k : Fin l) :
    (Finset.univ.filter (fun p : ROSPairSpace r l => p.1 k = p.2 k)).card * r ≤
      Fintype.card (ROSPairSpace r l) := by
  let slotBad := Finset.univ.filter (fun p : ROSPairSpace r l => p.1 k = p.2 k)
  let target : Finset (ROSPairSpace r l) :=
    Finset.univ ×ˢ
      Fintype.piFinset (fun j : Fin l => if j = k then ({0} : Finset (ZMod r)) else Finset.univ)
  have hmaps : Set.MapsTo (fun p : ROSPairSpace r l => (p.1, Function.update p.2 k 0))
      (slotBad : Set _) (target : Set _) := by
    intro p _
    simp only [Finset.mem_coe, target, Finset.mem_product, Finset.mem_univ, true_and,
      Fintype.mem_piFinset]
    intro j
    by_cases hj : j = k
    · subst hj; simp
    · simp [hj]
  have hinj : Set.InjOn (fun p : ROSPairSpace r l => (p.1, Function.update p.2 k 0))
      (slotBad : Set _) := by
    intro p1 hp1 p2 hp2 heq
    simp only [Finset.mem_coe, slotBad, Finset.mem_filter, Finset.mem_univ, true_and] at hp1 hp2
    dsimp only at heq
    have ⟨h1, h2⟩ := Prod.ext_iff.mp heq
    refine Prod.ext h1 ?_
    funext j
    by_cases hj : j = k
    · subst hj
      rw [← hp1, ← hp2, h1]
    · have := congrFun h2 j
      simpa [Function.update, hj] using this
  have hle : slotBad.card ≤ target.card := Finset.card_le_card_of_injOn _ hmaps hinj
  have htarget_mul : target.card * r = Fintype.card (ROSPairSpace r l) := by
    dsimp only [target]
    rw [Finset.card_product, Finset.card_univ, Fintype.card_piFinset]
    have hsplit := Finset.mul_prod_erase (Finset.univ : Finset (Fin l))
      (fun j : Fin l => (if j = k then ({0} : Finset (ZMod r)) else Finset.univ).card)
      (Finset.mem_univ k)
    rw [← hsplit]
    have hrest : ∏ j ∈ Finset.univ.erase k,
        (if j = k then ({0} : Finset (ZMod r)) else Finset.univ).card =
        ∏ _j ∈ Finset.univ.erase k, r := by
      refine Finset.prod_congr rfl ?_
      intro j hj
      simp [Finset.ne_of_mem_erase hj, ZMod.card]
    rw [hrest]
    simp only [ite_true, Finset.card_singleton, one_mul, Finset.prod_const,
      Finset.card_erase_of_mem (Finset.mem_univ k), Finset.card_univ, Fintype.card_fin]
    have hlpos : 1 ≤ l := by have := k.2; omega
    rw [mul_assoc, ← pow_succ, Nat.sub_add_cancel hlpos]
    simp [ROSPairSpace, Fintype.card_prod, Fintype.card_pi, ZMod.card]
  calc slotBad.card * r ≤ target.card * r := Nat.mul_le_mul_right r hle
    _ = Fintype.card (ROSPairSpace r l) := htarget_mul

/-- **Exact union-bound collision-failure cardinality**:
`|{(c0, c1) | ∃ j, c0 j = c1 j}| * r ≤ l * |ROSPairSpace r l|`. -/
theorem binary_ros_collision_card_mul_le (l : ℕ) :
    (Finset.univ.filter (fun p : ROSPairSpace r l => ∃ j : Fin l, p.1 j = p.2 j)).card * r ≤
      l * Fintype.card (ROSPairSpace r l) := by
  have hsub : Finset.univ.filter (fun p : ROSPairSpace r l => ∃ j : Fin l, p.1 j = p.2 j) ⊆
      Finset.univ.biUnion
        (fun k : Fin l => Finset.univ.filter (fun p : ROSPairSpace r l => p.1 k = p.2 k)) := by
    intro p hp
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_biUnion] at hp ⊢
    obtain ⟨j, hj⟩ := hp
    exact ⟨j, hj⟩
  have h1 : (Finset.univ.filter (fun p : ROSPairSpace r l => ∃ j : Fin l, p.1 j = p.2 j)).card ≤
      ∑ k : Fin l, (Finset.univ.filter (fun p : ROSPairSpace r l => p.1 k = p.2 k)).card :=
    le_trans (Finset.card_le_card hsub) Finset.card_biUnion_le
  calc (Finset.univ.filter (fun p : ROSPairSpace r l => ∃ j : Fin l, p.1 j = p.2 j)).card * r
      ≤ (∑ k : Fin l,
          (Finset.univ.filter (fun p : ROSPairSpace r l => p.1 k = p.2 k)).card) * r :=
        Nat.mul_le_mul_right r h1
    _ = ∑ k : Fin l,
          (Finset.univ.filter (fun p : ROSPairSpace r l => p.1 k = p.2 k)).card * r :=
        Finset.sum_mul _ _ _
    _ ≤ ∑ _k : Fin l, Fintype.card (ROSPairSpace r l) :=
        Finset.sum_le_sum (fun k _ => binary_ros_slot_bad_card_mul k)
    _ = l * Fintype.card (ROSPairSpace r l) := by simp

/-- **Exact rational collision-failure probability bound (`≤ l / r`)**:
over uniform independent challenge pairs `(c0, c1) ∈ (ZMod r)^l × (ZMod r)^l`, the probability
that the binary ROS solver aborts due to `c0 j = c1 j` at any session `j` is at most `l / r`. -/
theorem binary_ros_collision_prob_le_l_div_r (l : ℕ) :
    ((Finset.univ.filter (fun p : ROSPairSpace r l => ∃ j : Fin l, p.1 j = p.2 j)).card : ℚ) /
      (Fintype.card (ROSPairSpace r l) : ℚ) ≤ (l : ℚ) / (r : ℚ) := by
  have hrpos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr (Fact.out : Nat.Prime r).pos
  have hcardpos : (0 : ℚ) < (Fintype.card (ROSPairSpace r l) : ℚ) := by
    have : 0 < Fintype.card (ROSPairSpace r l) := by
      simp [ROSPairSpace, Fintype.card_prod, Fintype.card_pi, ZMod.card,
        (Fact.out : Nat.Prime r).pos]
    exact Nat.cast_pos.mpr this
  have hmul :
      ((Finset.univ.filter (fun p : ROSPairSpace r l => ∃ j : Fin l, p.1 j = p.2 j)).card : ℚ) *
        (r : ℚ) ≤ (l : ℚ) * (Fintype.card (ROSPairSpace r l) : ℚ) := by
    exact_mod_cast binary_ros_collision_card_mul_le (r := r) l
  exact (div_le_div_iff₀ hcardpos hrpos).mpr hmul

/-- **Single-session two-transcript ECDLP rewinding contrast**:
in contrast to concurrent `l`-session ROS forgery (which breaks Blind Schnorr without learning `x`),
rewinding a single Schnorr session on the same commitment `R` with two distinct challenges
`c₁ ≠ c₂` (`r • P = 0`, `r • Q = 0`) constructively extracts the secret key
`x = (s₁ - s₂) / (c₁ - c₂)` satisfying `[x]P = Q`. -/
theorem single_session_two_transcript_ecdlp (P Q R : G)
    (hordP : r • P = 0) (hordQ : r • Q = 0)
    (c₁ s₁ c₂ s₂ : ZMod r) (hne : c₁ ≠ c₂)
    (hv₁ : schnorrVerify P Q R c₁ s₁) (hv₂ : schnorrVerify P Q R c₂ s₂) :
    ecMul ((s₁ - s₂) / (c₁ - c₂)) P = Q := by
  have hrel : ecMul (c₁ - c₂) Q = ecMul (s₁ - s₂) P := by
    rw [ecMul_sub Q hordQ, ecMul_sub P hordP, hv₁, hv₂]
    abel
  exact ecMul_solve_of_ord P Q hordP hordQ (s₁ - s₂) (c₁ - c₂) (sub_ne_zero.mpr hne) hrel

end BinaryROSSolver

end BlindSchnorrBinaryROSECDLP
