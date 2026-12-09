/-
  Algebraic Soundness of Negation-Map Pollard-Rho Distinguished-Point
  Discrete Logarithm Extraction and Fruitless 2-Cycle Characterization
  on Odd Prime-Order Groups (Task T-0465).

  Core Lean 4 (no external imports, no sorry, no axiom, no native_decide).
  Formalizes:
    1. Modular congruence, prime-modulus inverse existence via Bezout's identity,
       and negation-class equivalence {X, -X} mod r.
    2. Signed affine walk states (a, b) representing [a]P + [b]Q under Q = [n]P,
       and exact discrete-log extraction for both + and - negation-class collisions
       whenever b1 - b2 != 0 or b1 + b2 != 0 (mod r).
    3. Exact affine-representation invariant across arbitrary iterated
       negation-canonicalized partition walk steps.
    4. Complete 4-case algebraic characterization of 2-cycles on {X, -X},
       including the classic sign-flipping self-reversing trap (S_j = S_i)
       and a formal proof that its collision denominator vanishes (b + (-b) = 0 mod r),
       certifying why the 2-cycle is fruitless.
-/

namespace ECDLP.NegationPollardRho

/-- Prime predicate on natural numbers. -/
def IsPrime (r : Nat) : Prop :=
  2 <= r /\ forall d : Nat, d ∣ r -> d = 1 \/ d = r

/-- Modular congruence x = y (mod r) over Int. -/
def ModEq (r : Nat) (x y : Int) : Prop :=
  (x - y) % (r : Int) = 0

/-- Negation-class equivalence {X, -X} mod r: x = y (mod r) or x = -y (mod r). -/
def NegEquiv (r : Nat) (x y : Int) : Prop :=
  ModEq r x y \/ ModEq r x (-y)

theorem modEq_refl (r : Nat) (x : Int) : ModEq r x x := by
  simp [ModEq]

theorem modEq_iff_dvd (r : Nat) (x y : Int) :
    ModEq r x y <-> (r : Int) ∣ (x - y) := by
  simp [ModEq, Int.dvd_iff_emod_eq_zero]

theorem modEq_symm (r : Nat) {x y : Int} (h : ModEq r x y) : ModEq r y x := by
  rw [modEq_iff_dvd] at h ⊢
  have hneg : y - x = -(x - y) := by omega
  rw [hneg]
  exact Int.dvd_neg.mpr h

theorem modEq_trans (r : Nat) {x y z : Int} (h1 : ModEq r x y) (h2 : ModEq r y z) :
    ModEq r x z := by
  rw [modEq_iff_dvd] at h1 h2 ⊢
  have hsum : x - z = (x - y) + (y - z) := by omega
  rw [hsum]
  exact Int.dvd_add h1 h2

theorem modEq_add (r : Nat) {x1 y1 x2 y2 : Int}
    (h1 : ModEq r x1 y1) (h2 : ModEq r x2 y2) :
    ModEq r (x1 + x2) (y1 + y2) := by
  rw [modEq_iff_dvd] at h1 h2 ⊢
  have hsum : (x1 + x2) - (y1 + y2) = (x1 - y1) + (x2 - y2) := by omega
  rw [hsum]
  exact Int.dvd_add h1 h2

theorem modEq_neg (r : Nat) {x y : Int} (h : ModEq r x y) : ModEq r (-x) (-y) := by
  rw [modEq_iff_dvd] at h ⊢
  have hneg : -x - -y = -(x - y) := by omega
  rw [hneg]
  exact Int.dvd_neg.mpr h

theorem modEq_mul_right (r : Nat) {x y : Int} (c : Int) (h : ModEq r x y) :
    ModEq r (x * c) (y * c) := by
  rw [modEq_iff_dvd] at h ⊢
  have hmul : x * c - y * c = (x - y) * c := by rw [Int.sub_mul]
  rw [hmul]
  exact Int.dvd_mul_of_dvd_left h

theorem modEq_mul_left (r : Nat) {x y : Int} (c : Int) (h : ModEq r x y) :
    ModEq r (c * x) (c * y) := by
  rw [Int.mul_comm c x, Int.mul_comm c y]
  exact modEq_mul_right r c h

/-- Core extended Euclidean algorithm returning (u, v) with a*u + b*v = gcd(a, b). -/
def extGcd (a b : Nat) : Int × Int :=
  if h : b = 0 then
    (1, 0)
  else
    let _ := h
    let r := extGcd b (a % b)
    (r.2, r.1 - ((a / b : Nat) : Int) * r.2)
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero h)

theorem extGcd_spec (a b : Nat) :
    (a : Int) * (extGcd a b).1 + (b : Int) * (extGcd a b).2 = (Nat.gcd a b : Int) := by
  unfold extGcd
  split
  · rename_i hb
    subst hb
    simp [Nat.gcd_zero_right]
  · rename_i hb
    have ih := extGcd_spec b (a % b)
    have hgcd : Nat.gcd a b = Nat.gcd b (a % b) := by
      rw [Nat.gcd_comm a b, Nat.gcd_rec b a, Nat.gcd_comm]
    rw [hgcd, ← ih]
    have hdiv : (a : Int) = (b : Int) * ((a / b : Nat) : Int) + ((a % b : Nat) : Int) := by
      have hnat : b * (a / b) + a % b = a := Nat.div_add_mod a b
      conv => lhs; rw [← hnat]
      exact (Int.natCast_add _ _).trans (by rw [Int.natCast_mul])
    dsimp only
    rw [Int.mul_sub]
    have hmul : (b : Int) * (((a / b : Nat) : Int) * (extGcd b (a % b)).2) =
                ((b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2 := by
      rw [Int.mul_assoc]
    rw [hmul]
    have hmul2 : (a : Int) * (extGcd b (a % b)).2 =
                 ((b : Int) * ((a / b : Nat) : Int)) * (extGcd b (a % b)).2 +
                 ((a % b : Nat) : Int) * (extGcd b (a % b)).2 := by
      conv => lhs; rw [hdiv]
      rw [Int.add_mul]
    omega
termination_by b
decreasing_by
  exact Nat.mod_lt a (Nat.pos_of_ne_zero ‹_›)

/-- Exact existence of a modular inverse for any integer d not divisible by prime r,
    constructed via our self-contained Bezout algorithm `extGcd`. -/
theorem exists_mod_inv_of_prime (r : Nat) (hr : IsPrime r) (d : Int)
    (hndvd : ¬ ((r : Int) ∣ d)) :
    exists inv : Int, ModEq r (d * inv) 1 := by
  let a : Nat := d.natAbs
  have hg_dvd_r : Nat.gcd a r ∣ r := Nat.gcd_dvd_right a r
  have hg_one : Nat.gcd a r = 1 := by
    rcases hr.2 (Nat.gcd a r) hg_dvd_r with h1 | hr_eq
    · exact h1
    · exfalso
      have hdvd_a : r ∣ a := by
        rw [← hr_eq]
        exact Nat.gcd_dvd_left a r
      have hdvd_d : (r : Int) ∣ d := by
        have h1 : (r : Int) ∣ (a : Int) := Int.ofNat_dvd.mpr hdvd_a
        exact Int.dvd_natAbs.mp h1
      exact hndvd hdvd_d
  have hbez := extGcd_spec a r
  rw [hg_one] at hbez
  by_cases hd : 0 <= d
  · have ha_eq : (a : Int) = d := Int.natAbs_of_nonneg hd
    rw [ha_eq] at hbez
    refine ⟨(extGcd a r).1, ?_⟩
    rw [modEq_iff_dvd]
    have hdiff : d * (extGcd a r).1 - 1 = (r : Int) * (-(extGcd a r).2) := by
      rw [Int.mul_neg]
      omega
    rw [hdiff]
    exact Int.dvd_mul_right (r : Int) (-(extGcd a r).2)
  · have ha_eq : (a : Int) = -d := Int.ofNat_natAbs_of_nonpos (by omega)
    rw [ha_eq] at hbez
    refine ⟨-(extGcd a r).1, ?_⟩
    rw [modEq_iff_dvd]
    have hdiff : d * (-(extGcd a r).1) - 1 = (r : Int) * (-(extGcd a r).2) := by
      rw [Int.mul_neg, Int.mul_neg]
      have hneg_mul : (-d) * (extGcd a r).1 = -(d * (extGcd a r).1) := Int.neg_mul d _
      omega
    rw [hdiff]
    exact Int.dvd_mul_right (r : Int) (-(extGcd a r).2)

-- ============================================================================
-- Section 1: Signed Affine Walk States & Exact Collision Extraction (Criterion 2)
-- ============================================================================

/-- Signed affine walk state (a, b) representing [a]P + [b]Q in <P> of order r. -/
structure WalkState where
  a : Int
  b : Int
deriving DecidableEq

/-- Exact discrete-log scalar value a + b*n of state (a, b) when Q = [n]P. -/
def WalkState.scalar (n : Int) (st : WalkState) : Int :=
  st.a + st.b * n

def WalkState.add (s1 s2 : WalkState) : WalkState :=
  ⟨s1.a + s2.a, s1.b + s2.b⟩

def WalkState.neg (s : WalkState) : WalkState :=
  ⟨-s.a, -s.b⟩

theorem WalkState.scalar_add (n : Int) (s1 s2 : WalkState) :
    (s1.add s2).scalar n = s1.scalar n + s2.scalar n := by
  dsimp [WalkState.add, WalkState.scalar]
  rw [Int.add_mul]
  omega

theorem WalkState.scalar_neg (n : Int) (s : WalkState) :
    s.neg.scalar n = -s.scalar n := by
  dsimp [WalkState.neg, WalkState.scalar]
  rw [Int.neg_mul]
  omega

/-- Criterion 2 (+ collision):
    If [a1]P + [b1]Q = +([a2]P + [b2]Q) (i.e. a1 + b1*n = a2 + b2*n mod r)
    and inv is a modular inverse of (b1 - b2) mod r, then
    (a2 - a1) * inv = n (mod r). -/
theorem extract_dlog_pos_collision (r : Nat) (n : Int) (s1 s2 : WalkState) (inv : Int)
    (hcoll : ModEq r (s1.scalar n) (s2.scalar n))
    (hinv : ModEq r ((s1.b - s2.b) * inv) 1) :
    ModEq r ((s2.a - s1.a) * inv) n := by
  have hlin : ModEq r (s2.a - s1.a) ((s1.b - s2.b) * n) := by
    rw [modEq_iff_dvd] at hcoll ⊢
    dsimp [WalkState.scalar] at hcoll
    have hrew : (s2.a - s1.a) - (s1.b - s2.b) * n = -((s1.a + s1.b * n) - (s2.a + s2.b * n)) := by
      rw [Int.sub_mul]
      omega
    rw [hrew]
    exact Int.dvd_neg.mpr hcoll
  have h1 : ModEq r ((s2.a - s1.a) * inv) (((s1.b - s2.b) * n) * inv) :=
    modEq_mul_right r inv hlin
  have hassoc : ((s1.b - s2.b) * n) * inv = ((s1.b - s2.b) * inv) * n := by
    calc ((s1.b - s2.b) * n) * inv
        = (s1.b - s2.b) * (n * inv) := Int.mul_assoc _ _ _
      _ = (s1.b - s2.b) * (inv * n) := by rw [Int.mul_comm n inv]
      _ = ((s1.b - s2.b) * inv) * n := by rw [← Int.mul_assoc]
  rw [hassoc] at h1
  have h2 : ModEq r (((s1.b - s2.b) * inv) * n) (1 * n) :=
    modEq_mul_right r n hinv
  rw [Int.one_mul] at h2
  exact modEq_trans r h1 h2

/-- Criterion 2 (- collision):
    If [a1]P + [b1]Q = -([a2]P + [b2]Q) (i.e. a1 + b1*n = -(a2 + b2*n) mod r)
    and inv is a modular inverse of (b1 + b2) mod r, then
    (-(a1 + a2)) * inv = n (mod r). -/
theorem extract_dlog_neg_collision (r : Nat) (n : Int) (s1 s2 : WalkState) (inv : Int)
    (hcoll : ModEq r (s1.scalar n) (-(s2.scalar n)))
    (hinv : ModEq r ((s1.b + s2.b) * inv) 1) :
    ModEq r ((-(s1.a + s2.a)) * inv) n := by
  have hlin : ModEq r (-(s1.a + s2.a)) ((s1.b + s2.b) * n) := by
    rw [modEq_iff_dvd] at hcoll ⊢
    dsimp [WalkState.scalar] at hcoll
    have hrew : -(s1.a + s2.a) - (s1.b + s2.b) * n = -((s1.a + s1.b * n) - -(s2.a + s2.b * n)) := by
      rw [Int.add_mul]
      omega
    rw [hrew]
    exact Int.dvd_neg.mpr hcoll
  have h1 : ModEq r ((-(s1.a + s2.a)) * inv) (((s1.b + s2.b) * n) * inv) :=
    modEq_mul_right r inv hlin
  have hassoc : ((s1.b + s2.b) * n) * inv = ((s1.b + s2.b) * inv) * n := by
    calc ((s1.b + s2.b) * n) * inv
        = (s1.b + s2.b) * (n * inv) := Int.mul_assoc _ _ _
      _ = (s1.b + s2.b) * (inv * n) := by rw [Int.mul_comm n inv]
      _ = ((s1.b + s2.b) * inv) * n := by rw [← Int.mul_assoc]
  rw [hassoc] at h1
  have h2 : ModEq r (((s1.b + s2.b) * inv) * n) (1 * n) :=
    modEq_mul_right r n hinv
  rw [Int.one_mul] at h2
  exact modEq_trans r h1 h2

/-- Complete existence-of-recovery theorem for both negation-class collision signs
    over any prime order r: if s1 and s2 collide in {X, -X} mod r and the corresponding
    denominator is nonzero mod r, there exists an explicit modular inverse recovering n mod r. -/
theorem extract_dlog_negation_class_complete (r : Nat) (hr : IsPrime r) (n : Int)
    (s1 s2 : WalkState)
    (hcoll : NegEquiv r (s1.scalar n) (s2.scalar n))
    (hden_pos : ModEq r (s1.scalar n) (s2.scalar n) -> ¬ ((r : Int) ∣ (s1.b - s2.b)))
    (hden_neg : ModEq r (s1.scalar n) (-(s2.scalar n)) -> ¬ ((r : Int) ∣ (s1.b + s2.b))) :
    (exists inv : Int, ModEq r ((s2.a - s1.a) * inv) n) \/
    (exists inv : Int, ModEq r ((-(s1.a + s2.a)) * inv) n) := by
  cases hcoll with
  | inl hpos =>
    left
    obtain ⟨inv, hinv⟩ := exists_mod_inv_of_prime r hr (s1.b - s2.b) (hden_pos hpos)
    exact ⟨inv, extract_dlog_pos_collision r n s1 s2 inv hpos hinv⟩
  | inr hneg =>
    right
    obtain ⟨inv, hinv⟩ := exists_mod_inv_of_prime r hr (s1.b + s2.b) (hden_neg hneg)
    exact ⟨inv, extract_dlog_neg_collision r n s1 s2 inv hneg hinv⟩

-- ============================================================================
-- Section 2: Iterated Negation-Canonicalized Walk Invariant (Criterion 3)
-- ============================================================================

/-- Parameters for a deterministic negation-map partition walk:
    - `flipSign x`: true iff x is replaced by its canonical representative -x before stepping;
    - `part x`: partition index h(x);
    - `table i`: precomputed affine step S_i = (u_i, v_i). -/
structure WalkConfig where
  r : Nat
  flipSign : Int -> Bool
  part : Int -> Nat
  table : Nat -> WalkState

/-- Group-level scalar step on Z/rZ (using only the canonicalized group element). -/
def groupStep (cfg : WalkConfig) (n : Int) (x : Int) : Int :=
  let x1 := if cfg.flipSign (x % cfg.r) then (-x) % cfg.r else x % cfg.r
  let st := cfg.table (cfg.part x1)
  (x1 + st.scalar n) % cfg.r

/-- State-level affine walk step tracking (a, b) alongside the group element. -/
def stateStep (cfg : WalkConfig) (n : Int) (st : WalkState) : WalkState :=
  let x := st.scalar n % cfg.r
  let st1 := if cfg.flipSign x then st.neg else st
  let x1 := st1.scalar n % cfg.r
  st1.add (cfg.table (cfg.part x1))

/-- Iterated group walk for k steps. -/
def iterGroup (cfg : WalkConfig) (n : Int) : Nat -> Int -> Int
  | 0, x => x
  | k + 1, x => iterGroup cfg n k (groupStep cfg n x)

/-- Iterated affine state walk for k steps. -/
def iterState (cfg : WalkConfig) (n : Int) : Nat -> WalkState -> WalkState
  | 0, st => st
  | k + 1, st => iterState cfg n k (stateStep cfg n st)

theorem modEq_emod (r : Nat) (x : Int) : ModEq r (x % (r : Int)) x := by
  rw [modEq_iff_dvd]
  have h : x % (r : Int) - x = -((r : Int) * (x / (r : Int))) := by
    have hdiv := Int.mul_ediv_add_emod x (r : Int)
    omega
  rw [h]
  exact Int.dvd_neg.mpr (Int.dvd_mul_right (r : Int) (x / (r : Int)))

theorem emod_eq_of_modEq (r : Nat) {x y : Int} (h : ModEq r x y) :
    x % (r : Int) = y % (r : Int) := by
  rw [modEq_iff_dvd] at h
  obtain ⟨k, hk⟩ := h
  have hx : x = y + (r : Int) * k := by omega
  rw [hx, Int.add_mul_emod_self_left]

/-- Single-step affine-representation invariant:
    if st represents x mod r, then stateStep(st) represents groupStep(x) mod r. -/
theorem stateStep_invariant (cfg : WalkConfig) (n : Int) (st : WalkState) (x : Int)
    (hrep : ModEq cfg.r (st.scalar n) x) :
    ModEq cfg.r ((stateStep cfg n st).scalar n) (groupStep cfg n x) := by
  have hxmod : st.scalar n % (cfg.r : Int) = x % (cfg.r : Int) := emod_eq_of_modEq cfg.r hrep
  dsimp [stateStep, groupStep]
  rw [hxmod]
  cases hfl : cfg.flipSign (x % (cfg.r : Int)) with
  | false =>
    simp only [Bool.false_eq_true, ↓reduceIte]
    rw [hxmod, WalkState.scalar_add]
    have h1 : ModEq cfg.r (st.scalar n) (x % (cfg.r : Int)) :=
      modEq_trans cfg.r hrep (modEq_symm cfg.r (modEq_emod cfg.r x))
    have h2 : ModEq cfg.r (st.scalar n + (cfg.table (cfg.part (x % (cfg.r : Int)))).scalar n)
                          (x % (cfg.r : Int) + (cfg.table (cfg.part (x % (cfg.r : Int)))).scalar n) :=
      modEq_add cfg.r h1 (modEq_refl cfg.r _)
    exact modEq_trans cfg.r h2 (modEq_symm cfg.r (modEq_emod cfg.r _))
  | true =>
    simp only [↓reduceIte]
    have hneg_rep : ModEq cfg.r (st.neg.scalar n) (-x) := by
      rw [WalkState.scalar_neg]
      exact modEq_neg cfg.r hrep
    have hneg_mod : st.neg.scalar n % (cfg.r : Int) = (-x) % (cfg.r : Int) :=
      emod_eq_of_modEq cfg.r hneg_rep
    rw [hneg_mod, WalkState.scalar_add]
    have h1 : ModEq cfg.r (st.neg.scalar n) ((-x) % (cfg.r : Int)) :=
      modEq_trans cfg.r hneg_rep (modEq_symm cfg.r (modEq_emod cfg.r (-x)))
    have h2 : ModEq cfg.r (st.neg.scalar n + (cfg.table (cfg.part ((-x) % (cfg.r : Int)))).scalar n)
                          ((-x) % (cfg.r : Int) + (cfg.table (cfg.part ((-x) % (cfg.r : Int)))).scalar n) :=
      modEq_add cfg.r h1 (modEq_refl cfg.r _)
    exact modEq_trans cfg.r h2 (modEq_symm cfg.r (modEq_emod cfg.r _))

/-- Criterion 3 (Iterated Affine-Representation Invariant):
    After any k >= 0 negation-canonicalized partition walk steps, the tracked affine
    state (a_k, b_k) satisfies a_k + b_k*n = x_k (mod r). -/
theorem iterState_invariant (cfg : WalkConfig) (n : Int) :
    forall (k : Nat) (st : WalkState) (x : Int),
      ModEq cfg.r (st.scalar n) x ->
      ModEq cfg.r ((iterState cfg n k st).scalar n) (iterGroup cfg n k x)
  | 0, _, _, hrep => hrep
  | k + 1, st, x, hrep =>
    iterState_invariant cfg n k (stateStep cfg n st) (groupStep cfg n x)
      (stateStep_invariant cfg n st x hrep)

-- ============================================================================
-- Section 3: Exact Characterization of Fruitless 2-Cycles on {X, -X} (Criterion 4)
-- ============================================================================

/-- Exact algebraic 2-step map on canonicalized representative x1:
    Step 1 adds s1 to get y = x1 + s1;
    Step 2 applies sign flip `flipY` (false => +y, true => -y) and adds s2. -/
def twoStepResult (x1 s1 s2 : Int) (flipY : Bool) : Int :=
  (if flipY then -(x1 + s1) else (x1 + s1)) + s2

/-- Criterion 4 (Complete 4-Case Algebraic Characterization of 2-Cycles on {X, -X}):
    The two-step image z = twoStepResult x1 s1 s2 flipY returns to the negation class
    {x1, -x1} mod r iff:
      - flipY = false (no sign reversal at y):
          (s1 + s2 = 0 mod r)  OR  (2*x1 + s1 + s2 = 0 mod r);
      - flipY = true  (sign reversal y -> -y):
          (2*x1 + s1 - s2 = 0 mod r)  OR  (s1 = s2 mod r). -/
theorem two_cycle_iff (r : Nat) (x1 s1 s2 : Int) (flipY : Bool) :
    NegEquiv r (twoStepResult x1 s1 s2 flipY) x1 <->
      match flipY with
      | false => ModEq r (s1 + s2) 0 \/ ModEq r (2 * x1 + s1 + s2) 0
      | true  => ModEq r (2 * x1 + s1 - s2) 0 \/ ModEq r s1 s2 := by
  cases flipY with
  | false =>
    dsimp [NegEquiv, twoStepResult, ModEq]
    constructor <;> intro h <;> rcases h with h1 | h2
    · left
      have heq : (s1 + s2) - 0 = (x1 + s1 + s2) - x1 := by omega
      rw [heq]; exact h1
    · right
      have heq : (2 * x1 + s1 + s2) - 0 = (x1 + s1 + s2) - (-x1) := by omega
      rw [heq]; exact h2
    · left
      have heq : (x1 + s1 + s2) - x1 = (s1 + s2) - 0 := by omega
      rw [heq]; exact h1
    · right
      have heq : (x1 + s1 + s2) - (-x1) = (2 * x1 + s1 + s2) - 0 := by omega
      rw [heq]; exact h2
  | true =>
    dsimp [NegEquiv, twoStepResult, ModEq]
    constructor <;> intro h <;> rcases h with h1 | h2
    · left
      have heq : (2 * x1 + s1 - s2) - 0 = -((-(x1 + s1) + s2) - x1) := by omega
      rw [heq]
      have hdvd := Int.dvd_iff_emod_eq_zero.mpr h1
      exact Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr hdvd)
    · right
      have heq : s1 - s2 = -((-(x1 + s1) + s2) - (-x1)) := by omega
      rw [heq]
      have hdvd := Int.dvd_iff_emod_eq_zero.mpr h2
      exact Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr hdvd)
    · left
      have heq : (-(x1 + s1) + s2) - x1 = -((2 * x1 + s1 - s2) - 0) := by omega
      rw [heq]
      have hdvd := Int.dvd_iff_emod_eq_zero.mpr h1
      exact Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr hdvd)
    · right
      have heq : (-(x1 + s1) + s2) - (-x1) = -(s1 - s2) := by omega
      rw [heq]
      have hdvd := Int.dvd_iff_emod_eq_zero.mpr h2
      exact Int.dvd_iff_emod_eq_zero.mp (Int.dvd_neg.mpr hdvd)

/-- Self-reversing trap corollary:
    Whenever step 1 flips sign (flipY = true) and step 2 uses the same step (S_j = S_i),
    the affine state st1 = (a1, b1) maps in two steps to st2 = -(st1 + S) + S = -st1,
    so (1) st2 lands in the exact negation class {-st1}, AND
       (2) the (-) collision denominator b1 + b2 = b1 + (-b1) = 0 vanishes identically,
           certifying why the 2-cycle is algebraically fruitless! -/
theorem self_reversing_trap_fruitless (st1 S : WalkState) :
    let st_mid := st1.add S
    let st2 := st_mid.neg.add S
    st2 = st1.neg /\ st1.b + st2.b = 0 := by
  dsimp [WalkState.add, WalkState.neg]
  cases st1 with
  | mk a1 b1 =>
    cases S with
    | mk u v =>
      constructor
      · congr 1 <;> omega
      · omega

end ECDLP.NegationPollardRho
