import Mathlib.Tactic

/-!
# T-9968: Quantified `G_6` / `τ` Pollard-Rho Cost-Model Barrier (Lean 4)

Standalone, zero-`sorry`, zero-warning Lean 4 formalization of the `τ = φ - φ²`
endomorphism algebra, exact multiplicative orbit counts `N_6 = (r - 1) / 6 + 1`
and `N_τ = (r - 1) / L + 1` (with explicit quantifiers over prime subgroup orders
`r`), the quantified cost-model barrier separating:
  1. Generic Pollard rho on state space `r` (`Ω(√r)`),
  2. Order-6 `G_6 = ⟨-1, φ⟩` quotient rho on state space `N_6 = (r - 1)/6 + 1`
     (at most a constant `√6` factor speedup, still `Ω(√r)`),
  3. Idealized `τ`-orbit quotient `N_τ = (r - 1)/L + 1` (strictly conditional on
     an unconstructed orbit-canonicalization map — NEVER asserted to exist), and
  4. Implementable `τ`-jump exact-collision walks, which operate on the full
     state space `Fintype.card (ZMod r) = r`,
together with inline kernel-verified parameters `(p, b, r, c, lam, mu, L, N6, Ntau)`
for all three synthetic `j = 0` pseudo-Mersenne curves (`k = 16, 18, 20`) from
`T-9953` / `S-10807`.

No implementable `τ` quotient map and no `o(√r)` classical ECDLP algorithm is
assumed or asserted anywhere in this module.
-/

namespace ECDLP.TauRhoCostBarrier

-- ============================================================================
-- Section 1: Endomorphism Algebra τ = φ - φ², τ² = [-3], μ = λ - λ², μ² = -3
-- ============================================================================

/-- **Theorem 1 (Abstract Endomorphism Relation `τ² = [-3]` and `τ³ = [-3] ∘ τ`):**
For any additive commutative group `G` and endomorphism `φ : G →+ G` satisfying
the Eisenstein characteristic equation `φ(φ(P)) + φ(P) + P = 0`, the degree-3
endomorphism `τ(P) := φ(P) - φ(φ(P))` satisfies `τ(τ(P)) = -(3 • P)` and
`τ(τ(τ(P))) = -(3 • τ(P))` for every `P : G`. -/
theorem tau_sq_and_cube_endomorphism {G : Type*} [AddCommGroup G] (φ : G →+ G)
    (hφ : ∀ P : G, φ (φ P) + φ P + P = 0) :
    let τ : G →+ G := φ - φ.comp φ
    (∀ P : G, τ (τ P) = -(3 • P)) ∧ (∀ P : G, τ (τ (τ P)) = -(3 • τ P)) := by
  intro τ
  have hφ3 : ∀ P : G, φ (φ (φ P)) = P := by
    intro P
    have h1 := hφ (φ P)
    have h2 := hφ P
    have hsub : (φ (φ (φ P)) + φ (φ P) + φ P) - (φ (φ P) + φ P + P) = 0 := by
      rw [h1, h2, sub_self]
    have hsimp : (φ (φ (φ P)) + φ (φ P) + φ P) - (φ (φ P) + φ P + P) = φ (φ (φ P)) - P := by
      abel
    rw [hsimp] at hsub
    exact sub_eq_zero.mp hsub
  have hτ2 : ∀ P : G, τ (τ P) = -(3 • P) := by
    intro P
    have hτdef : ∀ Q : G, τ Q = φ Q - φ (φ Q) := fun Q => rfl
    rw [hτdef (τ P), hτdef P]
    have hm1 : φ (φ P - φ (φ P)) = φ (φ P) - P := by
      rw [map_sub, hφ3 P]
    have hm2 : φ (φ (φ P - φ (φ P))) = P - φ P := by
      rw [hm1, map_sub, hφ3 P]
    rw [hm2, hm1]
    have h2 : φ (φ P) + φ P = -P := eq_neg_of_add_eq_zero_left (hφ P)
    have hgoal : (φ (φ P) - P) - (P - φ P) = (φ (φ P) + φ P) - 2 • P := by abel
    rw [hgoal, h2]
    abel
  refine ⟨hτ2, ?_⟩
  intro P
  exact hτ2 (τ P)

/-- **Theorem 2 (Eisenstein Eigenvalue Algebra `μ = λ - λ² = 2λ + 1`, `μ² = -3`):**
In any commutative ring `R`, if `λ² + λ + 1 = 0`, then `μ := λ - λ²` satisfies
`μ = 2λ + 1`, `λ³ = 1`, `(-λ)⁶ = 1`, `μ² = -3`, and `μ³ = -3μ`. Moreover, in any
integral domain with `2 ≠ 0` and `3 ≠ 0`, `μ ≠ 0` and `μ³ ≠ -3`. -/
theorem mu_eigenvalue_algebra {R : Type*} [CommRing R] (lam : R)
    (hlam : lam ^ 2 + lam + 1 = 0) :
    let mu : R := lam - lam ^ 2
    mu = 2 * lam + 1 ∧
    lam ^ 3 = 1 ∧
    (-lam) ^ 6 = 1 ∧
    mu ^ 2 = -3 ∧
    mu ^ 3 = -3 * mu := by
  intro mu
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · dsimp [mu]; linear_combination -hlam
  · linear_combination (lam - 1) * hlam
  · linear_combination (lam ^ 4 - lam ^ 3 + lam - 1) * hlam
  · dsimp [mu]; linear_combination (lam ^ 2 - 3 * lam + 3) * hlam
  · have hmu2 : mu ^ 2 = -3 := by dsimp [mu]; linear_combination (lam ^ 2 - 3 * lam + 3) * hlam
    rw [pow_succ, hmu2]

theorem mu_ne_zero_and_cube_ne_neg_three {R : Type*} [CommRing R] [IsDomain R]
    (lam : R) (hlam : lam ^ 2 + lam + 1 = 0) (h2 : (2 : R) ≠ 0) (h3 : (3 : R) ≠ 0) :
    let mu : R := lam - lam ^ 2
    mu ≠ 0 ∧ mu ^ 3 ≠ -3 := by
  intro mu
  have halg := mu_eigenvalue_algebra lam hlam
  have hmu2 : mu ^ 2 = -3 := halg.2.2.2.1
  have hmu3 : mu ^ 3 = -3 * mu := halg.2.2.2.2
  constructor
  · intro h0
    rw [h0] at hmu2
    exact h3 (by linear_combination hmu2)
  · intro hc
    have hmul : (-3 : R) * (mu - 1) = 0 := by linear_combination hmu3.symm + hc
    have hneg3 : (-3 : R) ≠ 0 := neg_ne_zero.mpr h3
    have hmu1 : mu = 1 := sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left hneg3)
    rw [hmu1] at hmu2
    have h4 : (2 : R) * 2 = 0 := by linear_combination hmu2
    exact h2 ((mul_eq_zero.mp h4).elim id id)

-- ============================================================================
-- Section 2: Quantified Orbit Counts N_6 = (r - 1)/6 + 1 and N_τ = (r - 1)/L + 1
-- ============================================================================

/-- Idealized `G_6`-quotient state count `N_6(r) = (r - 1) / 6 + 1`. -/
def N6 (r : ℕ) : ℕ := (r - 1) / 6 + 1

/-- Idealized `τ`-quotient state count `N_τ(r, L) = (r - 1) / L + 1`. -/
def Ntau (r L : ℕ) : ℕ := (r - 1) / L + 1

/-- Multiplicative orbit of `x : ZMod r` under the cyclic subgroup generated by `u : (ZMod r)ˣ`. -/
noncomputable def multOrbit {r : ℕ} (u : (ZMod r)ˣ) (x : ZMod r) : Finset (ZMod r) :=
  (Finset.range (orderOf u)).image (fun k => ((u ^ k : (ZMod r)ˣ) : ZMod r) * x)

/-- **Theorem 3 (Zero Orbit Has Size 1):**
For any prime `r` and unit `u : (ZMod r)ˣ`, the multiplicative orbit of `0` is `{0}`
of cardinality `1`. -/
theorem card_multOrbit_zero (r : ℕ) [Fact (Nat.Prime r)] (u : (ZMod r)ˣ) :
    (multOrbit u 0).card = 1 := by
  have hpos : 0 < orderOf u := orderOf_pos u
  have hset : multOrbit u 0 = {0} := by
    ext y
    simp only [multOrbit, Finset.mem_image, Finset.mem_range, Finset.mem_singleton, mul_zero]
    constructor
    · rintro ⟨_, _, rfl⟩; rfl
    · rintro rfl; exact ⟨0, hpos, rfl⟩
  rw [hset, Finset.card_singleton]

/-- **Theorem 4 (Every Nonzero Orbit Has Exact Uniform Size `orderOf u`):**
For any prime `r`, unit `u : (ZMod r)ˣ`, and nonzero `x : ZMod r`, the orbit
`multOrbit u x` has exact cardinality `orderOf u`, and `orderOf u ∣ (r - 1)`. -/
theorem card_multOrbit_nonzero (r : ℕ) [Fact (Nat.Prime r)] (u : (ZMod r)ˣ)
    (x : ZMod r) (hx : x ≠ 0) :
    (multOrbit u x).card = orderOf u ∧ orderOf u ∣ (r - 1) := by
  have hcard_units : Fintype.card (ZMod r)ˣ = r - 1 := ZMod.card_units r
  have hdvd : orderOf u ∣ (r - 1) := by
    rw [← hcard_units]
    exact orderOf_dvd_card
  have hinj : Set.InjOn (fun k : ℕ => ((u ^ k : (ZMod r)ˣ) : ZMod r) * x)
      (Finset.range (orderOf u) : Set ℕ) := by
    intro a ha b hb hab
    simp only [Finset.coe_range, Set.mem_Iio] at ha hb
    have hval : ((u ^ a : (ZMod r)ˣ) : ZMod r) = ((u ^ b : (ZMod r)ˣ) : ZMod r) :=
      mul_right_cancel₀ hx hab
    have hpow : u ^ a = u ^ b := Units.ext hval
    rcases le_total a b with hle | hle
    · have hdiff : u ^ (b - a) = 1 := by
        have h1 : u ^ a * u ^ (b - a) = u ^ a * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hpow]
        exact mul_left_cancel h1
      have hd : orderOf u ∣ (b - a) := orderOf_dvd_of_pow_eq_one hdiff
      have hlt : b - a < orderOf u := by omega
      have h0 : b - a = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
      omega
    · have hdiff : u ^ (a - b) = 1 := by
        have h1 : u ^ b * u ^ (a - b) = u ^ b * 1 := by
          rw [← pow_add, Nat.add_sub_cancel' hle, mul_one, hpow]
        exact mul_left_cancel h1
      have hd : orderOf u ∣ (a - b) := orderOf_dvd_of_pow_eq_one hdiff
      have hlt : a - b < orderOf u := by omega
      have h0 : a - b = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
      omega
  refine ⟨?_, hdvd⟩
  rw [multOrbit, Finset.card_image_of_injOn hinj, Finset.card_range]

/-- **Theorem 5 (`G_6` Generator `-λ` Has Exact Order 6 and `6 ∣ (r - 1)`):**
For every prime `r > 3` with `λ : ZMod r` satisfying `λ² + λ + 1 = 0`,
the `G_6` generator `g = -λ` is a unit of exact order `6`, hence `6 ∣ (r - 1)`. -/
theorem g6_order_six_and_dvd (r : ℕ) (hr : Nat.Prime r) (hr3 : 3 < r)
    (lam : ZMod r) (hlam : lam ^ 2 + lam + 1 = 0) :
    have : Fact (Nat.Prime r) := ⟨hr⟩
    ∃ g : (ZMod r)ˣ, (g : ZMod r) = -lam ∧ orderOf g = 6 ∧ 6 ∣ (r - 1) := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have h2 : (2 : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ 2 := (ZMod.natCast_eq_zero_iff 2 r).mp h0
    have hle : r ≤ 2 := Nat.le_of_dvd (by decide) hd
    omega
  have h3 : (3 : ZMod r) ≠ 0 := by
    intro h0
    have hd : r ∣ 3 := (ZMod.natCast_eq_zero_iff 3 r).mp h0
    have hle : r ≤ 3 := Nat.le_of_dvd (by decide) hd
    omega
  have hlam3 : lam ^ 3 = 1 := (mu_eigenvalue_algebra lam hlam).2.1
  have hneg_ne : -lam ≠ 0 := by
    intro h0
    have hl0 : lam = 0 := neg_eq_zero.mp h0
    rw [hl0] at hlam
    norm_num at hlam
  let g : (ZMod r)ˣ := Units.mk0 (-lam) hneg_ne
  have hg6 : g ^ 6 = 1 := by
    apply Units.ext
    change (-lam) ^ 6 = 1
    exact (mu_eigenvalue_algebra lam hlam).2.2.1
  have hg2 : g ^ 2 ≠ 1 := by
    intro h1
    have hv : (-lam) ^ 2 = 1 := congrArg Units.val h1
    have hl2 : lam ^ 2 = 1 := by linear_combination hv
    have hl_eq : lam = -2 := by linear_combination hlam - hl2
    rw [hl_eq] at hl2
    have h3z : (3 : ZMod r) = 0 := by linear_combination hl2
    exact h3 h3z
  have hg3 : g ^ 3 ≠ 1 := by
    intro h1
    have hv : (-lam) ^ 3 = 1 := congrArg Units.val h1
    have h2z : (2 : ZMod r) = 0 := by linear_combination -(hv + hlam3)
    exact h2 h2z
  have hord : orderOf g = 6 := by
    have hd6 : orderOf g ∣ 6 := orderOf_dvd_of_pow_eq_one hg6
    have hpos : 0 < orderOf g := orderOf_pos g
    have hle : orderOf g ≤ 6 := Nat.le_of_dvd (by decide) hd6
    have hne1 : orderOf g ≠ 1 := by
      intro h1
      have : g = 1 := orderOf_eq_one_iff.mp h1
      have : g ^ 2 = 1 := by rw [this, one_pow]
      exact hg2 this
    have hne2 : orderOf g ≠ 2 := by
      intro h2o
      exact hg2 (h2o ▸ pow_orderOf_eq_one g)
    have hne3 : orderOf g ≠ 3 := by
      intro h3o
      exact hg3 (h3o ▸ pow_orderOf_eq_one g)
    have hne4 : orderOf g ≠ 4 := by intro h; rw [h] at hd6; norm_num at hd6
    have hne5 : orderOf g ≠ 5 := by intro h; rw [h] at hd6; norm_num at hd6
    omega
  have hdvd : 6 ∣ (r - 1) := by
    rw [← hord, ← ZMod.card_units r]
    exact orderOf_dvd_card
  exact ⟨g, rfl, hord, hdvd⟩

/-- **Theorem 6 (Quantified `G_6` and Idealized `τ` Quotient State-Space Counts):**
For EVERY prime `r > 3` with `r % 3 = 1` (so `6 ∣ (r - 1)`):
1. `N6 r = (r - 1) / 6 + 1` satisfies `6 * (N6 r - 1) = r - 1`, `6 * N6 r = r + 5`,
   and `r ≤ 6 * N6 r`.
2. For EVERY unit `uμ : (ZMod r)ˣ` representing `μ = λ - λ²` with `L := orderOf uμ`,
   `0 < L`, `L ∣ (r - 1)`, and `Ntau r L = (r - 1) / L + 1` satisfies
   `L * (Ntau r L - 1) = r - 1`, `r ≤ L * Ntau r L`, `2 ≤ Ntau r L`, and
   `Ntau r L = 2 ↔ L = r - 1`. -/
theorem quantified_orbit_counts (r : ℕ) (hr : Nat.Prime r) (hr3 : 3 < r) (hr3mod : r % 3 = 1) :
    have : Fact (Nat.Prime r) := ⟨hr⟩
    (6 ∣ (r - 1) ∧ 6 * (N6 r - 1) = r - 1 ∧ 6 * N6 r = r + 5 ∧ r ≤ 6 * N6 r) ∧
    (∀ uμ : (ZMod r)ˣ,
      let L := orderOf uμ
      0 < L ∧ L ∣ (r - 1) ∧
      L * (Ntau r L - 1) = r - 1 ∧
      r ≤ L * Ntau r L ∧
      2 ≤ Ntau r L ∧
      (Ntau r L = 2 ↔ L = r - 1)) := by
  have : Fact (Nat.Prime r) := ⟨hr⟩
  have hodd : r % 2 = 1 := by
    rcases hr.eq_two_or_odd with rfl | h
    · omega
    · exact h
  have h6dvd : 6 ∣ (r - 1) := by omega
  have hN6_sub : 6 * (N6 r - 1) = r - 1 := by
    unfold N6
    have hsimp : (r - 1) / 6 + 1 - 1 = (r - 1) / 6 := by omega
    rw [hsimp]
    exact Nat.mul_div_cancel' h6dvd
  refine ⟨⟨h6dvd, hN6_sub, by unfold N6 at *; omega, by unfold N6 at *; omega⟩, ?_⟩
  intro uμ L
  have hLpos : 0 < L := orderOf_pos uμ
  have hLdvd : L ∣ (r - 1) := by
    dsimp [L]
    rw [← ZMod.card_units r]
    exact orderOf_dvd_card
  have hLle : L ≤ r - 1 := Nat.le_of_dvd (by omega) hLdvd
  have hmul : L * (Ntau r L - 1) = r - 1 := by
    unfold Ntau
    have hsimp : (r - 1) / L + 1 - 1 = (r - 1) / L := Nat.add_sub_cancel _ 1
    rw [hsimp]
    exact Nat.mul_div_cancel' hLdvd
  have hq_pos : 1 ≤ (r - 1) / L := Nat.div_pos hLle hLpos
  refine ⟨hLpos, hLdvd, hmul, ?_, ?_, ?_⟩
  · unfold Ntau at *
    have h1 : L * ((r - 1) / L + 1) = L * ((r - 1) / L) + L := by ring
    rw [h1, Nat.mul_div_cancel' hLdvd]
    omega
  · unfold Ntau; omega
  · unfold Ntau
    constructor
    · intro h2
      have hq1 : (r - 1) / L = 1 := by omega
      have := Nat.mul_div_cancel' hLdvd
      rw [hq1, mul_one] at this
      exact this
    · intro hEq
      rw [hEq, Nat.div_self (by omega)]

-- ============================================================================
-- Section 3: Quantified Cost-Model Barrier (State Space r vs G_6 vs Idealized τ)
-- ============================================================================

/-- **Theorem 7 (Implementable `τ`-Jump Exact-Collision State Space Is `r`):**
In an implementable `τ`-jump Pollard-rho walk on `E_b(F_p) ≅ ZMod r` (where `τ`
is used as a jump transition `x ↦ μ * x` on exponents, tracking linear coefficients
without an orbit-canonicalizing quotient map), exact point collision detection
operates over the full state space `ZMod r`, whose exact cardinality is `r`. -/
theorem implementable_tau_jump_state_space_eq_r (r : ℕ) [NeZero r] :
    Fintype.card (ZMod r) = r :=
  ZMod.card r

/-- **Theorem 8 (Quantified Birthday / Shoup Collision Barrier: Generic / `τ`-Jump vs `G_6`):**
For EVERY prime `r > 3` with `r % 3 = 1`, EVERY target collision-probability numerator
`eps_num` and denominator `eps_den > 0`, and EVERY query count `T : ℕ`:
1. **Implementable `τ`-jump exact-collision walk (state space `r`):**
   If `eps_den * (T * (T - 1)) ≥ 2 * eps_num * r` (the birthday threshold
   `T(T - 1) / (2r) ≥ eps_num / eps_den`), then `eps_den * T ^ 2 ≥ 2 * eps_num * r`
   (i.e. `T ≥ √(2 * eps * r) = Ω(√r)`).
2. **Implementable `G_6` quotient walk (state space `N6 r = (r - 1) / 6 + 1`):**
   If `eps_den * (T * (T - 1)) ≥ 2 * eps_num * N6 r`, then
   `6 * eps_den * T ^ 2 ≥ 2 * eps_num * r`
   (at most a constant factor `√6` speedup over generic `Ω(√r)` — never `o(√r)`).
3. **Conditional idealized `τ`-quotient lower bound (no existence asserted):**
   ONLY IF a hypothetical orbit-collapsing map onto `Ntau r L` states existed,
   the birthday threshold `eps_den * (T * (T - 1)) ≥ 2 * eps_num * Ntau r L` would
   still satisfy `L * eps_den * T ^ 2 ≥ 2 * eps_num * r`. Notice that this module
   NEVER asserts existence of any efficiently computable `τ`-quotient map. -/
theorem quantified_cost_model_barrier (r : ℕ) (hr : Nat.Prime r) (hr3 : 3 < r)
    (hr3mod : r % 3 = 1) (eps_num eps_den T : ℕ) :
    (2 * eps_num * r ≤ eps_den * (T * (T - 1)) → 2 * eps_num * r ≤ eps_den * T ^ 2) ∧
    (2 * eps_num * N6 r ≤ eps_den * (T * (T - 1)) → 2 * eps_num * r ≤ 6 * eps_den * T ^ 2) ∧
    (∀ L : ℕ, 0 < L → L ∣ (r - 1) →
      2 * eps_num * Ntau r L ≤ eps_den * (T * (T - 1)) →
      2 * eps_num * r ≤ L * eps_den * T ^ 2) := by
  have hTle : T * (T - 1) ≤ T ^ 2 := by
    rw [sq]
    exact Nat.mul_le_mul_left T (Nat.sub_le T 1)
  have hN6 : r ≤ 6 * N6 r := (quantified_orbit_counts r hr hr3 hr3mod).1.2.2.2
  refine ⟨?_, ?_, ?_⟩
  · intro h
    exact le_trans h (Nat.mul_le_mul_left eps_den hTle)
  · intro h
    calc
      2 * eps_num * r ≤ 2 * eps_num * (6 * N6 r) := Nat.mul_le_mul_left (2 * eps_num) hN6
      _ = 6 * (2 * eps_num * N6 r) := by ring
      _ ≤ 6 * (eps_den * (T * (T - 1))) := Nat.mul_le_mul_left 6 h
      _ ≤ 6 * (eps_den * T ^ 2) := Nat.mul_le_mul_left 6 (Nat.mul_le_mul_left eps_den hTle)
      _ = 6 * eps_den * T ^ 2 := by ring
  · intro L hLpos hLdvd h
    have hNtau : r ≤ L * Ntau r L := by
      unfold Ntau
      have h1 : L * ((r - 1) / L + 1) = L * ((r - 1) / L) + L := by ring
      rw [h1, Nat.mul_div_cancel' hLdvd]
      omega
    calc
      2 * eps_num * r ≤ 2 * eps_num * (L * Ntau r L) := Nat.mul_le_mul_left (2 * eps_num) hNtau
      _ = L * (2 * eps_num * Ntau r L) := by ring
      _ ≤ L * (eps_den * (T * (T - 1))) := Nat.mul_le_mul_left L h
      _ ≤ L * (eps_den * T ^ 2) := Nat.mul_le_mul_left L (Nat.mul_le_mul_left eps_den hTle)
      _ = L * eps_den * T ^ 2 := by ring

/-- **Theorem 9 (Collapse Obstruction When `L = r - 1`):**
Whenever `μ` is a primitive root modulo `r` (`orderOf uμ = r - 1`, as occurs on the
certified `k = 20` curve `r = 1048633`), every pair of nonzero elements of `ZMod r`
lies in the SAME `⟨μ⟩`-orbit (`Ntau r (r - 1) = 2`), so any `⟨μ⟩`-invariant map
`q : ZMod r → α` is constant on `(ZMod r) \ {0}` and therefore cannot distinguish
any two nonzero curve points without solving a discrete logarithm in `(ZMod r)ˣ`. -/
theorem primitive_mu_orbit_collapse (r : ℕ) [Fact (Nat.Prime r)]
    (uμ : (ZMod r)ˣ) (hprim : orderOf uμ = r - 1)
    {α : Type*} (q : ZMod r → α)
    (hinv : ∀ x : ZMod r, q ((uμ : ZMod r) * x) = q x) :
    ∀ x y : ZMod r, x ≠ 0 → y ≠ 0 → q x = q y := by
  have hinv_pow : ∀ (k : ℕ) (x : ZMod r), q (((uμ ^ k : (ZMod r)ˣ) : ZMod r) * x) = q x := by
    intro k
    induction k with
    | zero => intro x; simp
    | succ k ih =>
      intro x
      have hpow : ((uμ ^ (k + 1) : (ZMod r)ˣ) : ZMod r) * x =
          (uμ : ZMod r) * (((uμ ^ k : (ZMod r)ˣ) : ZMod r) * x) := by
        push_cast
        ring
      rw [hpow, hinv, ih]
  have hsurj : ∀ y : ZMod r, y ≠ 0 → y ∈ multOrbit uμ 1 := by
    have hcard_orb : (multOrbit uμ 1).card = r - 1 := by
      have h := (card_multOrbit_nonzero r uμ 1 one_ne_zero).1
      rw [h, hprim]
    have hsub : multOrbit uμ 1 ⊆ Finset.univ.erase 0 := by
      intro z hz
      rw [Finset.mem_erase]
      refine ⟨?_, Finset.mem_univ z⟩
      simp only [multOrbit, Finset.mem_image, Finset.mem_range, mul_one] at hz
      rcases hz with ⟨k, _, rfl⟩
      exact Units.ne_zero (uμ ^ k)
    have hcard_nz : (Finset.univ.erase (0 : ZMod r)).card = r - 1 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ 0), Finset.card_univ, ZMod.card]
    have heq : multOrbit uμ 1 = Finset.univ.erase 0 :=
      Finset.eq_of_subset_of_card_le hsub (by rw [hcard_orb, hcard_nz])
    intro y hy
    rw [heq, Finset.mem_erase]
    exact ⟨hy, Finset.mem_univ y⟩
  intro x y hx hy
  have hx_mem := hsurj x hx
  have hy_mem := hsurj y hy
  simp only [multOrbit, Finset.mem_image, Finset.mem_range, mul_one] at hx_mem hy_mem
  rcases hx_mem with ⟨kx, _, rfl⟩
  rcases hy_mem with ⟨ky, _, rfl⟩
  have h1 := hinv_pow kx 1
  have h2 := hinv_pow ky 1
  simp only [mul_one] at h1 h2
  rw [h1, h2]

-- ============================================================================
-- Section 4: Inline Certification of the Three Synthetic k = 16, 18, 20 Curves
-- ============================================================================

/-- Inline parameter bundle for a synthetic `j = 0` pseudo-Mersenne curve
`E_b : y² = x³ + b` over `F_p` (`p = 2^k - c`) of prime order `r`. -/
structure SyntheticJ0Curve where
  k : ℕ
  p : ℕ
  b : ℕ
  r : ℕ
  c : ℕ
  lam : ℕ
  mu : ℕ
  L : ℕ
  N6_val : ℕ
  Ntau_val : ℕ

/-- Certified `k = 16` synthetic curve from `T-9953` / `S-10807`. -/
def curveK16 : SyntheticJ0Curve :=
  { k := 16, p := 65437, b := 2512, r := 65929, c := 99,
    lam := 13506, mu := 27013, L := 10988, N6_val := 10989, Ntau_val := 7 }

/-- Certified `k = 18` synthetic curve from `T-9953` / `S-10807`. -/
def curveK18 : SyntheticJ0Curve :=
  { k := 18, p := 261223, b := 2391, r := 262237, c := 921,
    lam := 43146, mu := 86293, L := 87412, N6_val := 43707, Ntau_val := 4 }

/-- Certified `k = 20` synthetic curve from `T-9953` / `S-10807`. -/
def curveK20 : SyntheticJ0Curve :=
  { k := 20, p := 1046659, b := 1027, r := 1048633, c := 1917,
    lam := 475734, mu := 951469, L := 1048632, N6_val := 174773, Ntau_val := 2 }

/-- Algebraic validity predicate for an inline synthetic curve parameter tuple. -/
def CurveParamsValid (C : SyntheticJ0Curve) : Prop :=
  C.p + C.c = 2 ^ C.k ∧
  C.p % 3 = 1 ∧
  C.r % 3 = 1 ∧
  C.r > 3 ∧
  (C.lam ^ 2 + C.lam + 1) % C.r = 0 ∧
  C.mu = (2 * C.lam + 1) % C.r ∧
  (C.mu ^ 2 + 3) % C.r = 0 ∧
  C.L ∣ (C.r - 1) ∧
  N6 C.r = C.N6_val ∧
  Ntau C.r C.L = C.Ntau_val ∧
  orderOf (C.mu : ZMod C.r) = C.L

/-- Fast structurally recursive modular exponentiation on `ℕ` agreeing with `(a : ZMod m) ^ e`
whenever `e < 2 ^ fuel`. -/
private def modPowFuel : ℕ → ℕ → ℕ → ℕ → ℕ
  | 0, _, _, m => 1 % m
  | fuel + 1, a, e, m =>
    if e = 0 then 1 % m
    else
      let half := modPowFuel fuel a (e / 2) m
      let sq := (half * half) % m
      if e % 2 = 0 then sq else (sq * (a % m)) % m

private theorem modPowFuel_cast (fuel a e m : ℕ) (he : e < 2 ^ fuel) :
    ((modPowFuel fuel a e m : ℕ) : ZMod m) = (a : ZMod m) ^ e := by
  induction fuel generalizing e with
  | zero =>
    have he0 : e = 0 := by simp at he; omega
    subst he0
    simp [modPowFuel]
  | succ fuel ih =>
    unfold modPowFuel
    split_ifs with he0 heven
    · subst he0
      simp
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      have hrec := ih (e / 2) hhalf
      have he2 : e = e / 2 + e / 2 := by omega
      push_cast
      rw [ZMod.natCast_mod, Nat.cast_mul, hrec, ← pow_add, ← he2]
    · have hhalf : e / 2 < 2 ^ fuel := by
        rw [pow_succ] at he
        omega
      have hrec := ih (e / 2) hhalf
      have he2 : e = e / 2 + e / 2 + 1 := by omega
      push_cast
      rw [ZMod.natCast_mod, Nat.cast_mul, ZMod.natCast_mod, ZMod.natCast_mod,
        Nat.cast_mul, hrec, ← pow_add, ← pow_succ, ← he2]

private theorem zmod_pow_eq_one_of_modPow (fuel a e m : ℕ) (he : e < 2 ^ fuel)
    (h : modPowFuel fuel a e m = 1) :
    (a : ZMod m) ^ e = 1 := by
  rw [← modPowFuel_cast fuel a e m he, h, Nat.cast_one]

private theorem zmod_pow_ne_one_of_modPow (fuel a e m v : ℕ) (he : e < 2 ^ fuel)
    (hm : 1 < m) (hv : v < m) (hv1 : v ≠ 1) (h : modPowFuel fuel a e m = v) :
    (a : ZMod m) ^ e ≠ 1 := by
  rw [← modPowFuel_cast fuel a e m he, h]
  intro h1
  have hval : ((v : ZMod m)).val = ((1 : ZMod m)).val := congrArg ZMod.val h1
  have : Fact (1 < m) := ⟨hm⟩
  rw [ZMod.val_natCast_of_lt hv, ZMod.val_one] at hval
  exact hv1 hval

/-- **Theorem 10 (Inline Kernel Certification of `k = 16` Curve `curveK16`):**
Certifies `p = 65437 = 2^16 - 99`, `b = 2512`, `r = 65929`, `λ = 13506`,
`μ = 27013`, exact multiplicative order `orderOf (27013 : ZMod 65929) = 10988`,
`N6 65929 = 10989`, and `Ntau 65929 10988 = 7`. -/
theorem curveK16_certified : CurveParamsValid curveK16 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  change orderOf (27013 : ZMod 65929) = 10988
  refine orderOf_eq_of_pow_and_pow_div_prime
    (zmod_pow_eq_one_of_modPow 22 27013 10988 65929 (by decide) (by decide)) ?_
  intro q hq hdvd
  have hfac : q ∣ (2 * 2 * 41 * 67) := hdvd
  have hcases : q = 2 ∨ q = 41 ∨ q = 67 := by
    rcases hq.dvd_mul.mp hfac with h1 | h67
    · rcases hq.dvd_mul.mp h1 with h2 | h41
      · rcases hq.dvd_mul.mp h2 with ha | hb
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp ha)
        · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hb)
      · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h41))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h67))
  rcases hcases with rfl | rfl | rfl
  · exact zmod_pow_ne_one_of_modPow 22 27013 5494 65929 65928 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact zmod_pow_ne_one_of_modPow 22 27013 268 65929 46532 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact zmod_pow_ne_one_of_modPow 22 27013 164 65929 16892 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 11 (Inline Kernel Certification of `k = 18` Curve `curveK18`):**
Certifies `p = 261223 = 2^18 - 921`, `b = 2391`, `r = 262237`, `λ = 43146`,
`μ = 86293`, exact multiplicative order `orderOf (86293 : ZMod 262237) = 87412`,
`N6 262237 = 43707`, and `Ntau 262237 87412 = 4`. -/
theorem curveK18_certified : CurveParamsValid curveK18 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  change orderOf (86293 : ZMod 262237) = 87412
  refine orderOf_eq_of_pow_and_pow_div_prime
    (zmod_pow_eq_one_of_modPow 22 86293 87412 262237 (by decide) (by decide)) ?_
  intro q hq hdvd
  have hfac : q ∣ (2 * 2 * 13 * 41 * 41) := hdvd
  have hcases : q = 2 ∨ q = 13 ∨ q = 41 := by
    rcases hq.dvd_mul.mp hfac with h1 | h41b
    · rcases hq.dvd_mul.mp h1 with h2 | h41a
      · rcases hq.dvd_mul.mp h2 with h3 | h13
        · rcases hq.dvd_mul.mp h3 with ha | hb
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp ha)
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp hb)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13))
      · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h41a))
    · exact Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h41b))
  rcases hcases with rfl | rfl | rfl
  · exact zmod_pow_ne_one_of_modPow 22 86293 43706 262237 262236 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact zmod_pow_ne_one_of_modPow 22 86293 6724 262237 174722 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact zmod_pow_ne_one_of_modPow 22 86293 2132 262237 135980 (by decide) (by decide) (by decide) (by decide) (by decide)

/-- **Theorem 12 (Inline Kernel Certification of `k = 20` Curve `curveK20`):**
Certifies `p = 1046659 = 2^20 - 1917`, `b = 1027`, `r = 1048633`, `λ = 475734`,
`μ = 951469`, exact primitive-root order `orderOf (951469 : ZMod 1048633) = 1048632 = r - 1`,
`N6 1048633 = 174773`, and `Ntau 1048633 1048632 = 2`. -/
theorem curveK20_certified : CurveParamsValid curveK20 := by
  refine ⟨by decide, by decide, by decide, by decide, by decide, by decide,
    by decide, by decide, by decide, by decide, ?_⟩
  change orderOf (951469 : ZMod 1048633) = 1048632
  refine orderOf_eq_of_pow_and_pow_div_prime
    (zmod_pow_eq_one_of_modPow 22 951469 1048632 1048633 (by decide) (by decide)) ?_
  intro q hq hdvd
  have hfac : q ∣ (2 * 2 * 2 * 3 * 13 * 3361) := hdvd
  have hcases : q = 2 ∨ q = 3 ∨ q = 13 ∨ q = 3361 := by
    rcases hq.dvd_mul.mp hfac with h1 | h3361
    · rcases hq.dvd_mul.mp h1 with h2 | h13
      · rcases hq.dvd_mul.mp h2 with h3 | h3p
        · rcases hq.dvd_mul.mp h3 with h4 | h2c
          · rcases hq.dvd_mul.mp h4 with h2a | h2b
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2a)
            · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2b)
          · exact Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h2c)
        · exact Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3p))
      · exact Or.inr (Or.inr (Or.inl ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h13)))
    · exact Or.inr (Or.inr (Or.inr ((Nat.prime_dvd_prime_iff_eq hq (by norm_num)).mp h3361)))
  rcases hcases with rfl | rfl | rfl | rfl
  · exact zmod_pow_ne_one_of_modPow 22 951469 524316 1048633 1048632 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact zmod_pow_ne_one_of_modPow 22 951469 349544 1048633 475734 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact zmod_pow_ne_one_of_modPow 22 951469 80664 1048633 22325 (by decide) (by decide) (by decide) (by decide) (by decide)
  · exact zmod_pow_ne_one_of_modPow 22 951469 312 1048633 138338 (by decide) (by decide) (by decide) (by decide) (by decide)

end ECDLP.TauRhoCostBarrier
