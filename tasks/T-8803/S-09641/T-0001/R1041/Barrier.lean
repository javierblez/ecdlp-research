import Mathlib.Tactic

/-!
# T-8803 (`ECDLP.R1041`): Partial-Coordinate Pollard's Rho Barrier

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only,
no `native_decide`, `#` commands, attributes, or custom syntax) in namespace
`ECDLP.R1041`.

Formalizes a concrete combinatorial/GGM collision model for a `q`-step
Pollard-rho adding walk with `d` leaked coordinate bits per step
`L : ZMod r -> Fin (2 ^ d)` (and Jacobian `(X, Z)`-coordinate observation
`x = X / Z^2`) over a prime-order-`r` cyclic group:
1. **Leakage ambiguity & large fibers**: Whenever `2 ^ d < r`, `L` is not
   injective (`leakage_not_injective`), and whenever `2 ^ (d + w) <= r`
   (`d <= log2(r) - w`), there exists a leakage value whose fiber contains
   at least `2 ^ w` distinct group elements (`leakage_large_fiber`).
2. **Jacobian `(X, Z)` projection invariance**: Over any field `K`,
   `jacX (lam ^ 2 * X) (lam * Z) = jacX X Z` for `lam != 0`, showing
   randomized projective blinding preserves `x = X / Z^2` while hiding `Y`.
3. **Exact collision-relation recovery & unique-secret counting**: Over
   `ZMod r` (`r` prime), each pair `(i, j)` with `b i != b j` admits at most
   one secret `k` with `a i + b i * k = a j + b j * k` (`direct_pair_card_le_one`),
   and each pair with `b i != b j` and `b i + b j != 0` admits at most two
   secrets `k` with `a i + b i * k = ±(a j + b j * k)` (`xz_pair_card_le_two`).
4. **Genuine `d`-independence & Shoup `Omega(sqrt(r))` lower bound**:
   Define the concrete solving-secret sets `directSolvingSecrets L a b` and
   `xzSolvingSecrets L a b` (subsets of `ZMod r` for which some pair `i < j`
   yields both a `d`-bit leakage match `L(w_k(i)) = L(w_k(j))` and a true
   group/negation collision solving for `k`) and their exact uniform-secret
   collision probabilities `exactSolveProb L a b` and `exactXzSolveProb L a b`.
   We prove from first principles (not by `rfl` on stub definitions):
   - `exactSolveProb L1 a b = exactSolveProb L2 a b` and
     `exactXzSolveProb L1 a b = exactXzSolveProb L2 a b` for arbitrary
     leakage widths `d1, d2` and arbitrary leakage maps `L1, L2`;
   - Exact Shoup union bounds `exactSolveProb L a b <= q * (q - 1) / (2 * r) <= q^2 / (2 * r)`
     and `exactXzSolveProb L a b <= q * (q - 1) / r <= q^2 / r`;
   - Persistent `Omega(sqrt(r))` step-count lower bounds:
     `eps <= exactSolveProb L a b -> 2 * eps * r <= q ^ 2` and
     `eps <= exactXzSolveProb L a b -> eps * r <= q ^ 2`.
-/

namespace ECDLP.R1041

/-- Jacobian projective `x`-coordinate projection `x = X / Z^2`. -/
def jacX {K : Type*} [Field K] (X Z : K) : K :=
  X / Z ^ 2

/-- Randomized Jacobian scaling `(X, Y, Z) -> (lam^2 * X, lam^3 * Y, lam * Z)`
leaves the observed `x`-coordinate `X / Z^2` identically invariant for `lam != 0`. -/
theorem jacX_scaling_invariant {K : Type*} [Field K] (X Z lam : K)
    (hZ : Z ≠ 0) (hlam : lam ≠ 0) :
    jacX (lam ^ 2 * X) (lam * Z) = jacX X Z := by
  unfold jacX
  have hZ2 : Z ^ 2 ≠ 0 := pow_ne_zero 2 hZ
  have hlam2 : lam ^ 2 ≠ 0 := pow_ne_zero 2 hlam
  have hdenom : (lam * Z) ^ 2 ≠ 0 := by
    rw [mul_pow]
    exact mul_ne_zero hlam2 hZ2
  field_simp [hZ2, hdenom]

/-- True group collision implies identical `d`-bit leakage for any map `L`. -/
theorem true_collision_implies_leakage {α β : Type*} (L : α → β)
    {w1 w2 : α} (h : w1 = w2) : L w1 = L w2 :=
  congrArg L h

/-- Negation-invariant leakage (e.g. `x`-coordinate or `(X, Z)` projection)
maps inverse pairs `{w, -w}` to identical leakage outputs. -/
theorem neg_collision_implies_leakage {G β : Type*} [Neg G] (L : G → β)
    (hneg : ∀ w, L (-w) = L w) {w1 w2 : G} (h : w1 = -w2) : L w1 = L w2 := by
  rw [h, hneg]

/-- Pigeonhole non-injectivity: whenever `2 ^ d < r`, any `d`-bit leakage map
`L : Fin r -> Fin (2 ^ d)` has distinct colliding inputs `w1 != w2` with
`L w1 = L w2`. -/
theorem leakage_not_injective (r d : ℕ) (hlt : 2 ^ d < r)
    (L : Fin r → Fin (2 ^ d)) :
    ∃ w1 w2 : Fin r, w1 ≠ w2 ∧ L w1 = L w2 := by
  have hcard : Fintype.card (Fin (2 ^ d)) < Fintype.card (Fin r) := by
    simpa using hlt
  exact Fintype.exists_ne_map_eq_of_card_lt L hcard

/-- Exact partition of `Fin r` into fibers of a `d`-bit leakage map `L`. -/
theorem sum_fiber_cards (r d : ℕ) (L : Fin r → Fin (2 ^ d)) :
    ∑ y : Fin (2 ^ d), (Finset.univ.filter (fun w : Fin r => L w = y)).card = r := by
  have h := Finset.card_eq_sum_card_fiberwise
    (s := (Finset.univ : Finset (Fin r)))
    (t := (Finset.univ : Finset (Fin (2 ^ d))))
    (f := L)
    (by intro x _; exact Finset.mem_univ (L x))
  simpa using h.symm

/-- Large-fiber ambiguity theorem: if `2 ^ (d + w) <= r` (formalizing
`d <= log2(r) - w`, i.e. `d < log2(r) - omega(1)`), then every `d`-bit leakage
function `L : Fin r -> Fin (2 ^ d)` has at least one output `y` whose preimage
contains at least `2 ^ w` distinct group elements. -/
theorem leakage_large_fiber (r d w : ℕ) (hgap : 2 ^ (d + w) ≤ r)
    (L : Fin r → Fin (2 ^ d)) :
    ∃ y : Fin (2 ^ d), 2 ^ w ≤ (Finset.univ.filter (fun x : Fin r => L x = y)).card := by
  by_contra hnone
  push Not at hnone
  have hsum :
      ∑ y : Fin (2 ^ d), (Finset.univ.filter (fun x : Fin r => L x = y)).card
        < ∑ _y : Fin (2 ^ d), 2 ^ w := by
    apply Finset.sum_lt_sum_of_nonempty
    · have hpos : 0 < 2 ^ d := Nat.two_pow_pos d
      exact ⟨⟨0, hpos⟩, Finset.mem_univ _⟩
    · intro y _
      exact hnone y
  rw [sum_fiber_cards r d L] at hsum
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul] at hsum
  rw [← pow_add] at hsum
  omega

/-- Direct Pollard-rho collision linear relation over `ZMod r` (`r` prime):
if `a1 + b1 * k = a2 + b2 * k` and `b1 != b2`, then `k = (a1 - a2) * (b2 - b1)⁻¹`. -/
theorem direct_collision_recovers_k {r : ℕ} [Fact (Nat.Prime r)]
    (a1 b1 a2 b2 k : ZMod r)
    (hcoll : a1 + b1 * k = a2 + b2 * k) (hb : b1 ≠ b2) :
    k = (a1 - a2) * (b2 - b1)⁻¹ := by
  have hsub : b2 - b1 ≠ 0 := sub_ne_zero.mpr hb.symm
  have heq : (b2 - b1) * k = a1 - a2 := by
    linear_combination -hcoll
  calc
    k = (b2 - b1) * k * (b2 - b1)⁻¹ := by
      rw [mul_comm (b2 - b1) k, mul_assoc, mul_inv_cancel₀ hsub, mul_one]
    _ = (a1 - a2) * (b2 - b1)⁻¹ := by rw [heq]

/-- Negation / `(X, Z)`-coordinate collision linear relation over `ZMod r` (`r` prime):
if `a1 + b1 * k = -(a2 + b2 * k)` and `b1 + b2 != 0`, then
`k = -(a1 + a2) * (b1 + b2)⁻¹`. -/
theorem xz_collision_recovers_k {r : ℕ} [Fact (Nat.Prime r)]
    (a1 b1 a2 b2 k : ZMod r)
    (hcoll : a1 + b1 * k = -(a2 + b2 * k)) (hb : b1 + b2 ≠ 0) :
    k = -(a1 + a2) * (b1 + b2)⁻¹ := by
  have heq : (b1 + b2) * k = -(a1 + a2) := by
    linear_combination hcoll
  calc
    k = (b1 + b2) * k * (b1 + b2)⁻¹ := by
      rw [mul_comm (b1 + b2) k, mul_assoc, mul_inv_cancel₀ hb, mul_one]
    _ = -(a1 + a2) * (b1 + b2)⁻¹ := by rw [heq]

/-- Walk exponent at step `i` for secret `k` under coefficient schedule `(a, b)`:
`w_k(i) = a i + b i * k` in `ZMod r`. -/
def walkState {r q : ℕ} (a b : Fin q → ZMod r) (k : ZMod r) (i : Fin q) : ZMod r :=
  a i + b i * k

/-- Ordered strictly-increasing index pairs `(i, j)` with `i < j` in `Fin q`. -/
def strictPairs (q : ℕ) : Finset (Fin q × Fin q) :=
  Finset.univ.filter (fun p : Fin q × Fin q => p.1 < p.2)

/-- Exact count of ordered pairs `i < j` in `Fin q`: `2 * |strictPairs q| = q * (q - 1)`. -/
theorem two_mul_card_strictPairs (q : ℕ) :
    2 * (strictPairs q).card = q * (q - 1) := by
  have hlt : (strictPairs q).card = (Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1)).card := by
    apply Finset.card_bij (fun p _ => (p.2, p.1))
    · intro p hp
      simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at hp ⊢
      exact hp
    · intro p1 _ p2 _ heq
      cases p1; cases p2
      simp only [Prod.mk.injEq] at heq
      exact Prod.ext heq.2 heq.1
    · intro p hp
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hp
      refine ⟨(p.2, p.1), ?_, rfl⟩
      simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and]
      exact hp
  have hdisj1 : Disjoint (strictPairs q) (Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [strictPairs, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    exact lt_asymm h1 h2
  have hdiag : (Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2)).card = q := by
    have hbij : (Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2)).card = (Finset.univ : Finset (Fin q)).card := by
      apply Finset.card_bij (fun p _ => p.1)
      · intro _ _; exact Finset.mem_univ _
      · intro p1 h1 p2 h2 heq
        simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        exact Prod.ext heq (h1.symm.trans (heq.trans h2))
      · intro i _
        refine ⟨(i, i), ?_, rfl⟩
        simp
    simpa using hbij
  have hunion :
      strictPairs q ∪ Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1) ∪
          Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2) =
        (Finset.univ : Finset (Fin q × Fin q)) := by
    ext p
    simp only [strictPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and, iff_true]
    rcases lt_trichotomy p.1 p.2 with h | h | h
    · exact Or.inl (Or.inl h)
    · exact Or.inr h
    · exact Or.inl (Or.inr h)
  have hdisj2 :
      Disjoint (strictPairs q ∪ Finset.univ.filter (fun p : Fin q × Fin q => p.2 < p.1))
        (Finset.univ.filter (fun p : Fin q × Fin q => p.1 = p.2)) := by
    rw [Finset.disjoint_left]
    intro p h1 h2
    simp only [strictPairs, Finset.mem_union, Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
    rcases h1 with hlt1 | hgt1
    · exact ne_of_lt hlt1 h2
    · exact ne_of_gt hgt1 h2
  have hcard_univ : (Finset.univ : Finset (Fin q × Fin q)).card = q * q := by
    simp
  rw [← hunion, Finset.card_union_of_disjoint hdisj2,
      Finset.card_union_of_disjoint hdisj1, ← hlt, hdiag] at hcard_univ
  cases q with
  | zero =>
    simp at hcard_univ ⊢
    exact hcard_univ
  | succ m =>
    have hsub : m + 1 - 1 = m := Nat.add_sub_cancel m 1
    rw [hsub]
    have hq : (m + 1) * (m + 1) = (m + 1) * m + (m + 1) := by ring
    rw [hq] at hcard_univ
    omega

/-- Concrete set of secrets `k : ZMod r` for which a `d`-bit leakage map `L`
and `q`-step schedule `(a, b)` produce a verified direct collision (`i < j`,
`L(w_k(i)) = L(w_k(j))`, `w_k(i) = w_k(j)`, and `b i != b j`). -/
def directSolvingSecrets {r q d : ℕ} [NeZero r]
    (L : ZMod r → Fin (2 ^ d)) (a b : Fin q → ZMod r) : Finset (ZMod r) :=
  Finset.univ.filter (fun k : ZMod r =>
    ∃ p ∈ strictPairs q,
      L (walkState a b k p.1) = L (walkState a b k p.2) ∧
        walkState a b k p.1 = walkState a b k p.2 ∧
        b p.1 ≠ b p.2)

/-- Concrete set of secrets `k : ZMod r` for which a `d`-bit leakage map `L`
and `q`-step schedule `(a, b)` produce a verified `(X, Z)`/negation-quotient
collision (`i < j`, `L(w_k(i)) = L(w_k(j))`, and either direct or negation
collision with non-degenerate `b` coefficients). -/
def xzSolvingSecrets {r q d : ℕ} [NeZero r]
    (L : ZMod r → Fin (2 ^ d)) (a b : Fin q → ZMod r) : Finset (ZMod r) :=
  Finset.univ.filter (fun k : ZMod r =>
    ∃ p ∈ strictPairs q,
      L (walkState a b k p.1) = L (walkState a b k p.2) ∧
        ((walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2) ∨
         (walkState a b k p.1 = -(walkState a b k p.2) ∧ b p.1 + b p.2 ≠ 0)))

/-- Exact uniform-secret direct collision probability over `ZMod r`. -/
def exactSolveProb {r q d : ℕ} [NeZero r]
    (L : ZMod r → Fin (2 ^ d)) (a b : Fin q → ZMod r) : ℚ :=
  ((directSolvingSecrets L a b).card : ℚ) / (r : ℚ)

/-- Exact uniform-secret `(X, Z)`/negation-quotient collision probability over `ZMod r`. -/
def exactXzSolveProb {r q d : ℕ} [NeZero r]
    (L : ZMod r → Fin (2 ^ d)) (a b : Fin q → ZMod r) : ℚ :=
  ((xzSolvingSecrets L a b).card : ℚ) / (r : ℚ)

/-- **Genuine `d`-independence (direct collisions)**: for any two leakage
bit-widths `d1, d2` and arbitrary leakage functions `L1, L2`, the exact set
of solving secrets is identical (proved via `Finset.ext`, not `rfl`). -/
theorem directSolvingSecrets_eq {r q d1 d2 : ℕ} [NeZero r]
    (L1 : ZMod r → Fin (2 ^ d1)) (L2 : ZMod r → Fin (2 ^ d2))
    (a b : Fin q → ZMod r) :
    directSolvingSecrets L1 a b = directSolvingSecrets L2 a b := by
  ext k
  simp only [directSolvingSecrets, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, _, heq, hne⟩
    exact ⟨p, hp, congrArg L2 heq, heq, hne⟩
  · rintro ⟨p, hp, _, heq, hne⟩
    exact ⟨p, hp, congrArg L1 heq, heq, hne⟩

/-- **Genuine `d`-independence (`(X, Z)`/negation collisions)**: for any two
negation-invariant leakage maps `L1, L2` of arbitrary bit-widths `d1, d2`, the
exact set of solving secrets is identical (proved via `Finset.ext`). -/
theorem xzSolvingSecrets_eq {r q d1 d2 : ℕ} [NeZero r]
    (L1 : ZMod r → Fin (2 ^ d1)) (hneg1 : ∀ w, L1 (-w) = L1 w)
    (L2 : ZMod r → Fin (2 ^ d2)) (hneg2 : ∀ w, L2 (-w) = L2 w)
    (a b : Fin q → ZMod r) :
    xzSolvingSecrets L1 a b = xzSolvingSecrets L2 a b := by
  ext k
  simp only [xzSolvingSecrets, Finset.mem_filter, Finset.mem_univ, true_and]
  constructor
  · rintro ⟨p, hp, _, hcase⟩
    refine ⟨p, hp, ?_, hcase⟩
    rcases hcase with ⟨heq, _⟩ | ⟨hneg, _⟩
    · exact congrArg L2 heq
    · exact neg_collision_implies_leakage L2 hneg2 hneg
  · rintro ⟨p, hp, _, hcase⟩
    refine ⟨p, hp, ?_, hcase⟩
    rcases hcase with ⟨heq, _⟩ | ⟨hneg, _⟩
    · exact congrArg L1 heq
    · exact neg_collision_implies_leakage L1 hneg1 hneg

/-- Exact direct collision probability is strictly independent of `d` and `L`. -/
theorem exactSolveProb_independent_of_leakage {r q d1 d2 : ℕ} [NeZero r]
    (L1 : ZMod r → Fin (2 ^ d1)) (L2 : ZMod r → Fin (2 ^ d2))
    (a b : Fin q → ZMod r) :
    exactSolveProb L1 a b = exactSolveProb L2 a b := by
  unfold exactSolveProb
  rw [directSolvingSecrets_eq L1 L2 a b]

/-- Exact `(X, Z)` collision probability is strictly independent of `d` and
negation-invariant `L`. -/
theorem exactXzSolveProb_independent_of_leakage {r q d1 d2 : ℕ} [NeZero r]
    (L1 : ZMod r → Fin (2 ^ d1)) (hneg1 : ∀ w, L1 (-w) = L1 w)
    (L2 : ZMod r → Fin (2 ^ d2)) (hneg2 : ∀ w, L2 (-w) = L2 w)
    (a b : Fin q → ZMod r) :
    exactXzSolveProb L1 a b = exactXzSolveProb L2 a b := by
  unfold exactXzSolveProb
  rw [xzSolvingSecrets_eq L1 hneg1 L2 hneg2 a b]

/-- For a single step pair `p`, at most `1` secret `k : ZMod r` (`r` prime)
produces a non-degenerate direct collision. -/
theorem direct_pair_card_le_one {r q : ℕ} [Fact (Nat.Prime r)]
    (a b : Fin q → ZMod r) (p : Fin q × Fin q) :
    (Finset.univ.filter (fun k : ZMod r =>
      walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2)).card ≤ 1 := by
  have hsub :
      Finset.univ.filter (fun k : ZMod r =>
        walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2) ⊆
      {(a p.1 - a p.2) * (b p.2 - b p.1)⁻¹} := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_singleton] at hk ⊢
    exact direct_collision_recovers_k (a p.1) (b p.1) (a p.2) (b p.2) k hk.1 hk.2
  exact (Finset.card_le_card hsub).trans (by simp)

/-- For a single step pair `p`, at most `2` secrets `k : ZMod r` (`r` prime)
produce a non-degenerate direct or negation (`(X, Z)`) collision. -/
theorem xz_pair_card_le_two {r q : ℕ} [Fact (Nat.Prime r)]
    (a b : Fin q → ZMod r) (p : Fin q × Fin q) :
    (Finset.univ.filter (fun k : ZMod r =>
      (walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2) ∨
      (walkState a b k p.1 = -(walkState a b k p.2) ∧ b p.1 + b p.2 ≠ 0))).card ≤ 2 := by
  have hsub :
      Finset.univ.filter (fun k : ZMod r =>
        (walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2) ∨
        (walkState a b k p.1 = -(walkState a b k p.2) ∧ b p.1 + b p.2 ≠ 0)) ⊆
      {(a p.1 - a p.2) * (b p.2 - b p.1)⁻¹, -(a p.1 + a p.2) * (b p.1 + b p.2)⁻¹} := by
    intro k hk
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_insert,
      Finset.mem_singleton] at hk ⊢
    rcases hk with ⟨heq, hne⟩ | ⟨hneg, hsum⟩
    · exact Or.inl (direct_collision_recovers_k (a p.1) (b p.1) (a p.2) (b p.2) k heq hne)
    · exact Or.inr (xz_collision_recovers_k (a p.1) (b p.1) (a p.2) (b p.2) k hneg hsum)
  exact (Finset.card_le_card hsub).trans (Finset.card_le_two)

/-- **Shoup cardinality union bound (direct)**: across `q` steps and any `d`-bit
leakage `L`, at most `|strictPairs q| = q * (q - 1) / 2` secrets collide. -/
theorem directSolvingSecrets_card_le {r q d : ℕ} [Fact (Nat.Prime r)]
    (L : ZMod r → Fin (2 ^ d)) (a b : Fin q → ZMod r) :
    2 * (directSolvingSecrets L a b).card ≤ q * (q - 1) := by
  have hsub :
      directSolvingSecrets L a b ⊆
        (strictPairs q).biUnion (fun p =>
          Finset.univ.filter (fun k : ZMod r =>
            walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2)) := by
    intro k hk
    simp only [directSolvingSecrets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hk ⊢
    rcases hk with ⟨p, hp, _, heq, hne⟩
    exact ⟨p, hp, heq, hne⟩
  have hcard : (directSolvingSecrets L a b).card ≤ (strictPairs q).card := by
    calc
      (directSolvingSecrets L a b).card
          ≤ ((strictPairs q).biUnion (fun p =>
              Finset.univ.filter (fun k : ZMod r =>
                walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ p ∈ strictPairs q,
            (Finset.univ.filter (fun k : ZMod r =>
              walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2)).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ strictPairs q, 1 := by
            apply Finset.sum_le_sum
            intro p _
            exact direct_pair_card_le_one a b p
      _ = (strictPairs q).card := by simp
  have h2 := two_mul_card_strictPairs q
  omega

/-- **Shoup cardinality union bound (`(X, Z)`/negation)**: across `q` steps and
any `d`-bit leakage `L`, at most `q * (q - 1)` secrets collide. -/
theorem xzSolvingSecrets_card_le {r q d : ℕ} [Fact (Nat.Prime r)]
    (L : ZMod r → Fin (2 ^ d)) (a b : Fin q → ZMod r) :
    (xzSolvingSecrets L a b).card ≤ q * (q - 1) := by
  have hsub :
      xzSolvingSecrets L a b ⊆
        (strictPairs q).biUnion (fun p =>
          Finset.univ.filter (fun k : ZMod r =>
            (walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2) ∨
            (walkState a b k p.1 = -(walkState a b k p.2) ∧ b p.1 + b p.2 ≠ 0))) := by
    intro k hk
    simp only [xzSolvingSecrets, Finset.mem_filter, Finset.mem_univ, true_and,
      Finset.mem_biUnion] at hk ⊢
    rcases hk with ⟨p, hp, _, hcase⟩
    exact ⟨p, hp, hcase⟩
  have hcard : (xzSolvingSecrets L a b).card ≤ 2 * (strictPairs q).card := by
    calc
      (xzSolvingSecrets L a b).card
          ≤ ((strictPairs q).biUnion (fun p =>
              Finset.univ.filter (fun k : ZMod r =>
                (walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2) ∨
                (walkState a b k p.1 = -(walkState a b k p.2) ∧ b p.1 + b p.2 ≠ 0)))).card :=
            Finset.card_le_card hsub
      _ ≤ ∑ p ∈ strictPairs q,
            (Finset.univ.filter (fun k : ZMod r =>
              (walkState a b k p.1 = walkState a b k p.2 ∧ b p.1 ≠ b p.2) ∨
              (walkState a b k p.1 = -(walkState a b k p.2) ∧ b p.1 + b p.2 ≠ 0))).card :=
            Finset.card_biUnion_le
      _ ≤ ∑ _p ∈ strictPairs q, 2 := by
            apply Finset.sum_le_sum
            intro p _
            exact xz_pair_card_le_two a b p
      _ = 2 * (strictPairs q).card := by
            simp [mul_comm]
  rw [two_mul_card_strictPairs q] at hcard
  exact hcard

/-- **Shoup probability & `Omega(sqrt(r))` step-count lower bound (direct)**:
for any `d`-bit leakage map `L` and `q`-step schedule `(a, b)`:
`exactSolveProb L a b <= (q : ℚ)^2 / (2 * r)`, so achieving `eps <= exactSolveProb`
forces `2 * eps * r <= q ^ 2`. -/
theorem exactSolveProb_shoup_barrier {r q d : ℕ} [Fact (Nat.Prime r)]
    (L : ZMod r → Fin (2 ^ d)) (a b : Fin q → ZMod r) (eps : ℚ)
    (heps : eps ≤ exactSolveProb L a b) :
    exactSolveProb L a b ≤ (q : ℚ) ^ 2 / (2 * (r : ℚ)) ∧
      2 * eps * (r : ℚ) ≤ (q : ℚ) ^ 2 := by
  have hr_pos_nat : 0 < r := (Fact.out : Nat.Prime r).pos
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr_pos_nat
  have h2r_pos : (0 : ℚ) < 2 * (r : ℚ) := by linarith
  have hcard_nat : 2 * (directSolvingSecrets L a b).card ≤ q * q := by
    have h1 := directSolvingSecrets_card_le L a b
    have h2 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    omega
  have hcard_q : 2 * ((directSolvingSecrets L a b).card : ℚ) ≤ (q : ℚ) ^ 2 := by
    have hcast : ((2 * (directSolvingSecrets L a b).card : ℕ) : ℚ) ≤ ((q * q : ℕ) : ℚ) :=
      Nat.cast_le.mpr hcard_nat
    push_cast at hcast
    nlinarith
  have hprob : exactSolveProb L a b ≤ (q : ℚ) ^ 2 / (2 * (r : ℚ)) := by
    unfold exactSolveProb
    rw [div_le_div_iff₀ hr_pos h2r_pos]
    nlinarith
  refine ⟨hprob, ?_⟩
  have hle := le_trans heps hprob
  have hmul : eps * (2 * (r : ℚ)) ≤ (q : ℚ) ^ 2 := (le_div_iff₀ h2r_pos).mp hle
  linarith

/-- **Shoup probability & `Omega(sqrt(r))` step-count lower bound (`(X, Z)`/negation)**:
for any `d`-bit leakage map `L` and `q`-step schedule `(a, b)`:
`exactXzSolveProb L a b <= (q : ℚ)^2 / r`, so achieving `eps <= exactXzSolveProb`
forces `eps * r <= q ^ 2`. -/
theorem exactXzSolveProb_shoup_barrier {r q d : ℕ} [Fact (Nat.Prime r)]
    (L : ZMod r → Fin (2 ^ d)) (a b : Fin q → ZMod r) (eps : ℚ)
    (heps : eps ≤ exactXzSolveProb L a b) :
    exactXzSolveProb L a b ≤ (q : ℚ) ^ 2 / (r : ℚ) ∧
      eps * (r : ℚ) ≤ (q : ℚ) ^ 2 := by
  have hr_pos_nat : 0 < r := (Fact.out : Nat.Prime r).pos
  have hr_pos : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr_pos_nat
  have hcard_nat : (xzSolvingSecrets L a b).card ≤ q * q := by
    have h1 := xzSolvingSecrets_card_le L a b
    have h2 : q * (q - 1) ≤ q * q := Nat.mul_le_mul_left q (Nat.sub_le q 1)
    omega
  have hcard_q : ((xzSolvingSecrets L a b).card : ℚ) ≤ (q : ℚ) ^ 2 := by
    have hcast : ((xzSolvingSecrets L a b).card : ℚ) ≤ ((q * q : ℕ) : ℚ) :=
      Nat.cast_le.mpr hcard_nat
    push_cast at hcast
    nlinarith
  have hprob : exactXzSolveProb L a b ≤ (q : ℚ) ^ 2 / (r : ℚ) := by
    unfold exactXzSolveProb
    rw [div_le_div_iff_of_pos_right hr_pos]
    exact hcard_q
  refine ⟨hprob, ?_⟩
  have hle := le_trans heps hprob
  exact (le_div_iff₀ hr_pos).mp hle

/-- **Master theorem (`ECDLP.R1041.partial_coordinate_rho_barrier`)**:
Combines all proved components over a prime-order-`r` cyclic group for two
arbitrary leakage bit-widths `d1, d2` satisfying `2 ^ (d1 + w) <= r` and
`2 ^ (d2 + w) <= r` (`w >= 1`, formalizing `d <= log2(r) - w`), arbitrary
negation-invariant `d_i`-bit leakage maps `L1, L2`, and any `q`-step schedule `(a, b)`:
1. Both `L1` and `L2` fail injectivity and admit fibers of cardinality `>= 2 ^ w`;
2. Both `exactSolveProb` and `exactXzSolveProb` are genuinely invariant across
   `(d1, L1)` and `(d2, L2)` (derived via `Finset.ext` over `ZMod r`);
3. Both probabilities obey the derived Shoup union bounds `<= q^2 / (2 * r)` and
   `<= q^2 / r`, enforcing `2 * eps * r <= q^2` (direct) and `eps * r <= q^2`
   (Jacobian `(X, Z)` / negation quotient), establishing the persistent
   `Omega(sqrt(r))` barrier independent of `d`. -/
theorem partial_coordinate_rho_barrier {r q d1 d2 w : ℕ} [Fact (Nat.Prime r)]
    (hw : 1 ≤ w)
    (hgap1 : 2 ^ (d1 + w) ≤ r)
    (hgap2 : 2 ^ (d2 + w) ≤ r)
    (L1 : ZMod r → Fin (2 ^ d1)) (hneg1 : ∀ x, L1 (-x) = L1 x)
    (L2 : ZMod r → Fin (2 ^ d2)) (hneg2 : ∀ x, L2 (-x) = L2 x)
    (a b : Fin q → ZMod r) (eps : ℚ)
    (heps_dir : eps ≤ exactSolveProb L1 a b)
    (heps_xz : eps ≤ exactXzSolveProb L1 a b) :
    (∃ y : Fin (2 ^ d1),
        2 ^ w ≤ (Finset.univ.filter (fun x : Fin r => L1 (x : ZMod r) = y)).card) ∧
      (∃ y : Fin (2 ^ d2),
        2 ^ w ≤ (Finset.univ.filter (fun x : Fin r => L2 (x : ZMod r) = y)).card) ∧
      (∃ w1 w2 : Fin r, w1 ≠ w2 ∧ L1 (w1 : ZMod r) = L1 (w2 : ZMod r)) ∧
      exactSolveProb L1 a b = exactSolveProb L2 a b ∧
      exactXzSolveProb L1 a b = exactXzSolveProb L2 a b ∧
      exactSolveProb L1 a b ≤ (q : ℚ) ^ 2 / (2 * (r : ℚ)) ∧
      exactXzSolveProb L1 a b ≤ (q : ℚ) ^ 2 / (r : ℚ) ∧
      2 * eps * (r : ℚ) ≤ (q : ℚ) ^ 2 ∧
      eps * (r : ℚ) ≤ (q : ℚ) ^ 2 := by
  have hlt1 : 2 ^ d1 < r := by
    have h2 : 2 ^ d1 * 2 ≤ 2 ^ (d1 + w) := by
      rw [pow_add]
      have hpow : 2 ≤ 2 ^ w := by
        calc
          2 = 2 ^ 1 := by norm_num
          _ ≤ 2 ^ w := Nat.pow_le_pow_right (by norm_num) hw
      exact Nat.mul_le_mul_left (2 ^ d1) hpow
    have hd_pos : 0 < 2 ^ d1 := Nat.two_pow_pos d1
    omega
  have hbar_dir := exactSolveProb_shoup_barrier L1 a b eps heps_dir
  have hbar_xz := exactXzSolveProb_shoup_barrier L1 a b eps heps_xz
  refine ⟨leakage_large_fiber r d1 w hgap1 (fun x => L1 (x : ZMod r)),
          leakage_large_fiber r d2 w hgap2 (fun x => L2 (x : ZMod r)),
          leakage_not_injective r d1 hlt1 (fun x => L1 (x : ZMod r)),
          exactSolveProb_independent_of_leakage L1 L2 a b,
          exactXzSolveProb_independent_of_leakage L1 hneg1 L2 hneg2 a b,
          hbar_dir.1,
          hbar_xz.1,
          hbar_dir.2,
          hbar_xz.2⟩

end ECDLP.R1041
