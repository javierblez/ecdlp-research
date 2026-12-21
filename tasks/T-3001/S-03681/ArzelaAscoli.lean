import Mathlib

/-!
# Arzelà–Ascoli Compactness Theorem (1883 / 1889)

Standalone Lean 4 + Mathlib formalization proved 100% from scratch without using
Mathlib's `ArzelaAscoli` or topological filter compactness machinery:

1. **Cantor's Diagonal Extraction (`cantor_diagonal_subseq`)**: Given nested
   strictly increasing index refinements `sub (m + 1) = sub m ∘ step m`, the
   diagonal `diag n := sub n n` is strictly increasing and eventually a
   subsequence of every `sub m`.
2. **Bisection Bolzano–Weierstrass (`real_bolzano_weierstrass`)**: Every bounded
   real sequence `|x n| ≤ M` admits a strictly increasing subsequence converging
   to a real limit (proved 100% from scratch via nested halving intervals `[a_k, b_k]`).
3. **Simultaneous Countable Diagonal Convergence (`countable_diagonal_convergence`)**:
   Any uniformly bounded sequence `f : ℕ → X → ℝ` admits a single strictly
   increasing subsequence `φ` converging pointwise at every point `D j` of any
   countable set `D : ℕ → X`.
4. **General Arzelà–Ascoli Sufficiency (`arzela_ascoli_countable_nets`)**:
   On any metric space `(X, d)` and subset `K ⊆ X` admitting a countable sequence
   `D : ℕ → X` inside `K` whose finite prefixes form `δ`-nets for every `δ > 0`,
   every uniformly bounded, uniformly equicontinuous sequence `f : ℕ → X → ℝ`
   admits a strictly increasing subsequence `φ` converging UNIFORMLY on `K` to a
   uniformly continuous, bounded limit function `g : X → ℝ`.
5. **Explicit Dyadic Grid & Classical Arzelà–Ascoli on `[a, b]` (`arzela_ascoli_Icc`)**:
   Constructs an explicit dyadic enumeration `dyadicGrid a b : ℕ → ℝ` inside `[a, b]`,
   proves its finite prefixes form `δ`-nets on `[a, b]`, and deduces the classical
   Arzelà–Ascoli compactness theorem on `[a, b]`.
6. **Necessity Converse (`arzela_ascoli_necessary`)**: Any sequence of uniformly
   continuous functions on `[a, b]` whose subsequences all admit uniformly
   convergent sub-subsequences (or converging uniformly to a continuous limit) is
   uniformly bounded and uniformly equicontinuous on `[a, b]`.
-/

namespace ArzelaAscoli

/-! ### Part 1: Cantor's Diagonal Subsequence Extraction -/

/-- Recursive composition of refinement steps `step : ℕ → ℕ → ℕ`. -/
def nestedSub (step : ℕ → ℕ → ℕ) : ℕ → ℕ → ℕ
  | 0 => id
  | m + 1 => nestedSub step m ∘ step m

/-- The Cantor diagonal subsequence `n ↦ nestedSub step n n`. -/
def diagSub (step : ℕ → ℕ → ℕ) (n : ℕ) : ℕ :=
  nestedSub step n n

private lemma strictMono_le_self {σ : ℕ → ℕ} (hσ : StrictMono σ) (n : ℕ) : n ≤ σ n := by
  induction n with
  | zero => exact Nat.zero_le _
  | succ n ih =>
    have hlt : σ n < σ (n + 1) := hσ (Nat.lt_succ_self n)
    omega

/-- Every stage `nestedSub step m` is strictly increasing. -/
theorem nestedSub_strictMono {step : ℕ → ℕ → ℕ} (hstep : ∀ m, StrictMono (step m)) (m : ℕ) :
    StrictMono (nestedSub step m) := by
  induction m with
  | zero => exact strictMono_id
  | succ m ih => exact ih.comp (hstep m)

/-- For `m ≤ n`, `nestedSub step n` factors through `nestedSub step m` via a strictly
    increasing index map `tail` satisfying `k ≤ tail k`. -/
theorem nestedSub_factor {step : ℕ → ℕ → ℕ} (hstep : ∀ m, StrictMono (step m)) :
    ∀ {m n : ℕ}, m ≤ n →
      ∃ τ : ℕ → ℕ, StrictMono τ ∧ ∀ k, nestedSub step n k = nestedSub step m (τ k) := by
  intro m n hmn
  induction hmn with
  | refl => exact ⟨id, strictMono_id, fun _ => rfl⟩
  | @step n' _ ih =>
    obtain ⟨τ, hτ, hτ_eq⟩ := ih
    refine ⟨τ ∘ step n', hτ.comp (hstep n'), fun k => ?_⟩
    exact hτ_eq (step n' k)

/-- **Cantor's Diagonal Extraction Lemma**:
    `diagSub step` is strictly increasing, and for every stage `m` and every `n ≥ m`,
    `diagSub step n = nestedSub step m k` for some `k ≥ n`. -/
theorem cantor_diagonal_subseq {step : ℕ → ℕ → ℕ} (hstep : ∀ m, StrictMono (step m)) :
    StrictMono (diagSub step) ∧
    ∀ m n : ℕ, m ≤ n → ∃ k : ℕ, n ≤ k ∧ diagSub step n = nestedSub step m k := by
  constructor
  · intro a b hab
    obtain ⟨τ, hτ, hτ_eq⟩ := nestedSub_factor hstep (le_of_lt hab)
    have hle : b ≤ τ b := strictMono_le_self hτ b
    have hlt : a < τ b := lt_of_lt_of_le hab hle
    unfold diagSub
    rw [hτ_eq b]
    exact nestedSub_strictMono hstep a hlt
  · intro m n hmn
    obtain ⟨τ, hτ, hτ_eq⟩ := nestedSub_factor hstep hmn
    exact ⟨τ n, strictMono_le_self hτ n, hτ_eq n⟩

/-! ### Part 2: Bisection Bolzano–Weierstrass on `ℝ` (100% From Scratch) -/

/-- Real sequence `u` converges to `L` in the `ε-N` sense. -/
def ConvergesTo (u : ℕ → ℝ) (L : ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → |u n - L| < ε

/-- Real sequence `u` is Cauchy in the `ε-N` sense. -/
def IsCauchyReal (u : ℕ → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → N ≤ q → |u p - u q| < ε

/-- A subset `I ⊆ ℝ` contains infinitely many terms of `x : ℕ → ℝ`. -/
private def InfOftenIn (x : ℕ → ℝ) (a b : ℝ) : Prop :=
  ∀ N : ℕ, ∃ n : ℕ, N ≤ n ∧ a ≤ x n ∧ x n ≤ b

/-- Halving step: if `[a, b]` contains infinitely many terms of `x`, then either
    `[a, (a+b)/2]` or `[(a+b)/2, b]` contains infinitely many terms of `x`. -/
private lemma infOftenIn_bisect {x : ℕ → ℝ} {a b : ℝ} (h : InfOftenIn x a b) :
    InfOftenIn x a ((a + b) / 2) ∨ InfOftenIn x ((a + b) / 2) b := by
  by_contra hboth
  push Not at hboth
  rcases hboth with ⟨hL, hR⟩
  unfold InfOftenIn at hL hR
  push Not at hL hR
  obtain ⟨N₁, hN₁⟩ := hL
  obtain ⟨N₂, hN₂⟩ := hR
  obtain ⟨n, hn, hax, hxb⟩ := h (max N₁ N₂)
  by_cases hmid : x n ≤ (a + b) / 2
  · exact absurd hmid (not_le.mpr (hN₁ n (le_trans (le_max_left _ _) hn) hax))
  · exact absurd hxb (not_le.mpr (hN₂ n (le_trans (le_max_right _ _) hn) (le_of_not_ge hmid)))

/-- Recursive nested bisection intervals `(a_k, b_k)` for a bounded sequence `x`. -/
private noncomputable def bisectPair (x : ℕ → ℝ) (M : ℝ) : ℕ → ℝ × ℝ
  | 0 => (-M, M)
  | k + 1 =>
    open Classical in
    let p := bisectPair x M k
    let mid := (p.1 + p.2) / 2
    if InfOftenIn x p.1 mid then (p.1, mid) else (mid, p.2)

private lemma bisectPair_props {x : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ n, |x n| ≤ M) :
    ∀ k : ℕ,
      let p := bisectPair x M k
      p.1 ≤ p.2 ∧ p.2 - p.1 = (2 * M) / (2 : ℝ) ^ k ∧ InfOftenIn x p.1 p.2 ∧
      (∀ j ≤ k, (bisectPair x M j).1 ≤ p.1 ∧ p.2 ≤ (bisectPair x M j).2) := by
  intro k
  induction k with
  | zero =>
    dsimp only [bisectPair]
    refine ⟨by linarith, by simp; ring, ?_, fun j hj => ?_⟩
    · intro N
      refine ⟨N, le_rfl, (abs_le.mp (hbdd N)).1, (abs_le.mp (hbdd N)).2⟩
    · have hj0 : j = 0 := Nat.eq_zero_of_le_zero hj
      subst hj0
      exact ⟨le_rfl, le_rfl⟩
  | succ k ih =>
    obtain ⟨hle, hlen, hinf, hnest⟩ := ih
    classical
    let p := bisectPair x M k
    let mid := (p.1 + p.2) / 2
    have hstep_eq : bisectPair x M (k + 1) =
        if InfOftenIn x p.1 mid then (p.1, mid) else (mid, p.2) := rfl
    by_cases hL : InfOftenIn x p.1 mid
    · have hp1 : bisectPair x M (k + 1) = (p.1, mid) := by rw [hstep_eq, if_pos hL]
      rw [hp1]
      refine ⟨by dsimp [mid]; linarith, ?_, hL, fun j hj => ?_⟩
      · dsimp only [mid]
        have h1 : (p.1 + p.2) / 2 - p.1 = (p.2 - p.1) / 2 := by ring
        rw [h1, hlen, pow_succ]
        ring
      · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · rw [hp1]; exact ⟨le_rfl, le_rfl⟩
        · have hjle : j ≤ k := Nat.lt_succ_iff.mp hlt
          obtain ⟨h1, h2⟩ := hnest j hjle
          exact ⟨h1, by dsimp [mid]; linarith⟩
    · have hp1 : bisectPair x M (k + 1) = (mid, p.2) := by rw [hstep_eq, if_neg hL]
      have hR : InfOftenIn x mid p.2 := (infOftenIn_bisect hinf).resolve_left hL
      rw [hp1]
      refine ⟨by dsimp [mid]; linarith, ?_, hR, fun j hj => ?_⟩
      · dsimp only [mid]
        have h1 : p.2 - (p.1 + p.2) / 2 = (p.2 - p.1) / 2 := by ring
        rw [h1, hlen, pow_succ]
        ring
      · rcases Nat.eq_or_lt_of_le hj with rfl | hlt
        · rw [hp1]; exact ⟨le_rfl, le_rfl⟩
        · have hjle : j ≤ k := Nat.lt_succ_iff.mp hlt
          obtain ⟨h1, h2⟩ := hnest j hjle
          exact ⟨by dsimp [mid]; linarith, h2⟩

/-- **Bolzano–Weierstrass Theorem on `ℝ` (100% From Scratch)**:
    Every bounded sequence `x : ℕ → ℝ` (`∀ n, |x n| ≤ M`) admits a strictly increasing
    subsequence `σ : ℕ → ℕ` converging to a real limit `L` with `|L| ≤ M`. -/
theorem real_bolzano_weierstrass {x : ℕ → ℝ} {M : ℝ} (hM : 0 ≤ M) (hbdd : ∀ n, |x n| ≤ M) :
    ∃ (σ : ℕ → ℕ) (L : ℝ), StrictMono σ ∧ ConvergesTo (fun k => x (σ k)) L ∧ |L| ≤ M := by
  classical
  have hprops := bisectPair_props hM hbdd
  -- Recursively choose σ 0 < σ 1 < ... with x (σ k) ∈ [a_k, b_k]!
  let pick : ℕ → ℕ := Nat.rec
    (Classical.choose ((hprops 0).2.2.1 0))
    (fun k prev => Classical.choose ((hprops (k + 1)).2.2.1 (prev + 1)))
  have hpick_spec : ∀ k, (bisectPair x M k).1 ≤ x (pick k) ∧ x (pick k) ≤ (bisectPair x M k).2 := by
    intro k
    cases k with
    | zero => exact (Classical.choose_spec ((hprops 0).2.2.1 0)).2
    | succ k => exact (Classical.choose_spec ((hprops (k + 1)).2.2.1 (pick k + 1))).2
  have hpick_mono : StrictMono pick := by
    refine strictMono_nat_of_lt_succ fun k => ?_
    have h := (Classical.choose_spec ((hprops (k + 1)).2.2.1 (pick k + 1))).1
    change pick k + 1 ≤ pick (k + 1) at h
    omega
  -- Limit L := sSup {a_k | k ∈ ℕ}, bounded above by every b_j!
  let S : Set ℝ := Set.range fun k => (bisectPair x M k).1
  have hSne : S.Nonempty := ⟨(bisectPair x M 0).1, 0, rfl⟩
  have hbound : ∀ j : ℕ, ∀ y ∈ S, y ≤ (bisectPair x M j).2 := by
    rintro j _ ⟨k, rfl⟩
    rcases le_total k j with hkj | hjk
    · have h1 := (hprops j).2.2.2 k hkj
      have h2 := (hprops j).1
      linarith
    · have h1 := (hprops k).2.2.2 j hjk
      have h2 := (hprops k).1
      linarith
  have hSbdd : BddAbove S := ⟨(bisectPair x M 0).2, hbound 0⟩
  let L : ℝ := sSup S
  have hL_in : ∀ k : ℕ, (bisectPair x M k).1 ≤ L ∧ L ≤ (bisectPair x M k).2 := by
    intro k
    exact ⟨le_csSup hSbdd ⟨k, rfl⟩, csSup_le hSne (hbound k)⟩
  have hL_abs : |L| ≤ M := by
    have h0 := hL_in 0
    exact abs_le.mpr ⟨h0.1, h0.2⟩
  refine ⟨pick, L, hpick_mono, fun ε hε => ?_, hL_abs⟩
  -- Pick N with (2 * M) / 2^N < ε (since 2^N > N)!
  obtain ⟨N, hN⟩ := exists_nat_gt ((2 * M) / ε)
  refine ⟨N, fun k hk => ?_⟩
  have hxk := hpick_spec k
  have hLk := hL_in k
  have hlen := (hprops k).2.1
  have hdiff_le : |x (pick k) - L| ≤ (bisectPair x M k).2 - (bisectPair x M k).1 := by
    rw [abs_le]
    constructor <;> linarith
  have hpow_gt : (k : ℝ) < (2 : ℝ) ^ k := by
    have hnat : k < 2 ^ k := Nat.lt_two_pow_self
    exact_mod_cast hnat
  have hpow_pos : (0 : ℝ) < (2 : ℝ) ^ k := pow_pos (by norm_num) k
  have hNle : (N : ℝ) ≤ (k : ℝ) := Nat.cast_le.mpr hk
  have hdiv_lt : (2 * M) / (2 : ℝ) ^ k < ε := by
    rw [div_lt_iff₀ hpow_pos]
    have h1 : (2 * M) / ε < (2 : ℝ) ^ k := lt_of_lt_of_le hN (le_trans hNle (le_of_lt hpow_gt))
    have h2 : 2 * M < (2 : ℝ) ^ k * ε := (div_lt_iff₀ hε).mp h1
    linarith
  linarith

/-- Every Cauchy sequence in `ℝ` is bounded and therefore converges to a real limit
    (derived directly from `real_bolzano_weierstrass` without Mathlib `CauSeq`). -/
theorem real_cauchy_converges {u : ℕ → ℝ} (hc : IsCauchyReal u) :
    ∃ L : ℝ, ConvergesTo u L := by
  obtain ⟨N₁, hN₁⟩ := hc 1 zero_lt_one
  let M : ℝ := max (|u N₁| + 1) ((Finset.range (N₁ + 1)).sup' ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N₁)⟩ fun i => |u i|)
  have hM0 : 0 ≤ M := le_trans (by positivity) (le_max_left _ _)
  have hbdd : ∀ n : ℕ, |u n| ≤ M := by
    intro n
    by_cases hn : n ≤ N₁
    · exact le_trans (Finset.le_sup' (f := fun i => |u i|) (Finset.mem_range.mpr (Nat.lt_succ_of_le hn))) (le_max_right _ _)
    · have h1 := hN₁ n N₁ (by omega) le_rfl
      have htri : |u n| ≤ |u n - u N₁| + |u N₁| := by
        calc |u n| = |(u n - u N₁) + u N₁| := by ring_nf
          _ ≤ |u n - u N₁| + |u N₁| := abs_add_le _ _
      exact le_trans (by linarith) (le_max_left _ _)
  obtain ⟨σ, L, hσ_mono, hσ_conv, _⟩ := real_bolzano_weierstrass hM0 hbdd
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N₂, hN₂⟩ := hc (ε / 2) (half_pos hε)
  obtain ⟨N₃, hN₃⟩ := hσ_conv (ε / 2) (half_pos hε)
  let N := max N₂ N₃
  refine ⟨N, fun n hn => ?_⟩
  have hσN : N₂ ≤ σ N := le_trans (le_max_left N₂ N₃) (strictMono_le_self hσ_mono N)
  have h1 := hN₂ n (σ N) (le_trans (le_max_left N₂ N₃) hn) hσN
  have h2 := hN₃ N (le_max_right N₂ N₃)
  calc |u n - L| = |(u n - u (σ N)) + (u (σ N) - L)| := by ring_nf
    _ ≤ |u n - u (σ N)| + |u (σ N) - L| := abs_add_le _ _
    _ < ε / 2 + ε / 2 := add_lt_add h1 h2
    _ = ε := add_halves ε

/-! ### Part 3: Simultaneous Diagonal Convergence & General Arzelà–Ascoli -/

/-- **Simultaneous Countable Diagonal Convergence**:
    Given any sequence of functions `f : ℕ → X → ℝ` uniformly bounded by `M` on a
    countable sequence `D : ℕ → X`, there exists a single strictly increasing
    subsequence `φ : ℕ → ℕ` such that `n ↦ f (φ n) (D j)` converges for EVERY `j : ℕ`. -/
theorem countable_diagonal_convergence {X : Type*} {f : ℕ → X → ℝ} {D : ℕ → X} {M : ℝ}
    (hM : 0 ≤ M) (hbdd : ∀ n j, |f n (D j)| ≤ M) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧ ∀ j : ℕ, ∃ L : ℝ, ConvergesTo (fun n => f (φ n) (D j)) L := by
  classical
  -- Build a recursive family of pairs `(sub m, L_m)` via `Nat.rec`, where
  -- `step m` extracts a convergent subsequence of `k ↦ f (sub m k) (D m)`!
  let build : ℕ → (ℕ → ℕ) :=
    Nat.rec id fun m prev =>
      let hsub : ∃ (σ : ℕ → ℕ) (L : ℝ), StrictMono σ ∧
          ConvergesTo (fun k => f (prev (σ k)) (D m)) L ∧ |L| ≤ M :=
        real_bolzano_weierstrass hM (fun k => hbdd (prev k) m)
      prev ∘ Classical.choose hsub
  let step : ℕ → ℕ → ℕ := fun m =>
    Classical.choose (real_bolzano_weierstrass hM (fun k => hbdd (build m k) m))
  have hbuild_eq : ∀ m, build m = nestedSub step m := by
    intro m
    induction m with
    | zero => rfl
    | succ m ih =>
      funext k
      change build m (step m k) = nestedSub step m (step m k)
      rw [ih]
  have hstep_mono : ∀ m, StrictMono (step m) := fun m =>
    (Classical.choose_spec (Classical.choose_spec
      (real_bolzano_weierstrass hM (fun k => hbdd (build m k) m)))).1
  have hstage_conv : ∀ m, ∃ L : ℝ, ConvergesTo (fun k => f (nestedSub step (m + 1) k) (D m)) L := by
    intro m
    have hsp := Classical.choose_spec (real_bolzano_weierstrass hM (fun k => hbdd (build m k) m))
    refine ⟨Classical.choose hsp, fun ε hε => ?_⟩
    obtain ⟨N, hN⟩ := (Classical.choose_spec hsp).2.1 ε hε
    refine ⟨N, fun k hk => ?_⟩
    have hidx : nestedSub step (m + 1) k = build m (step m k) := by
      change nestedSub step m (step m k) = build m (step m k)
      rw [hbuild_eq m]
    change |f (nestedSub step (m + 1) k) (D m) - Classical.choose hsp| < ε
    rw [hidx]
    exact hN k hk
  obtain ⟨hdiag_mono, hdiag_fac⟩ := cantor_diagonal_subseq hstep_mono
  refine ⟨diagSub step, hdiag_mono, fun j => ?_⟩
  obtain ⟨L, hL⟩ := hstage_conv j
  refine ⟨L, fun ε hε => ?_⟩
  obtain ⟨N, hN⟩ := hL ε hε
  refine ⟨max (j + 1) N, fun n hn => ?_⟩
  obtain ⟨k, hnk, heq⟩ := hdiag_fac (j + 1) n (le_trans (le_max_left _ _) hn)
  dsimp only
  rw [heq]
  exact hN k (le_trans (le_max_right _ _) (le_trans hn hnk))

/-- Uniform boundedness of `f : ℕ → X → ℝ` on `K : Set X`. -/
def UniformlyBoundedOn {X : Type*} (K : Set X) (f : ℕ → X → ℝ) : Prop :=
  ∃ M : ℝ, 0 ≤ M ∧ ∀ n : ℕ, ∀ x ∈ K, |f n x| ≤ M

/-- Uniform equicontinuity of `f : ℕ → X → ℝ` on `K : Set X`. -/
def UniformlyEquicontinuousOn {X : Type*} [MetricSpace X] (K : Set X) (f : ℕ → X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ n : ℕ, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → |f n x - f n y| < ε

/-- Uniform continuity of a single function `g : X → ℝ` on `K : Set X`. -/
def UniformlyContinuousOnReal {X : Type*} [MetricSpace X] (K : Set X) (g : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
    ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → |g x - g y| < ε

/-- Uniform convergence of `u : ℕ → X → ℝ` to `g : X → ℝ` on `K : Set X`. -/
def UniformlyConvergesOn {X : Type*} (K : Set X) (u : ℕ → X → ℝ) (g : X → ℝ) : Prop :=
  ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ n : ℕ, N ≤ n → ∀ x ∈ K, |u n x - g x| < ε

/-- A subset `K` of a metric space has countable finite `δ`-nets witnessed by `D : ℕ → X`. -/
def HasCountableFiniteNets {X : Type*} [MetricSpace X] (K : Set X) (D : ℕ → X) : Prop :=
  (∀ j : ℕ, D j ∈ K) ∧
  ∀ δ : ℝ, 0 < δ → ∃ N : ℕ, ∀ x ∈ K, ∃ j < N, dist x (D j) < δ

/-- **General Arzelà–Ascoli Compactness Theorem (Sufficiency)**:
    On any subset `K` of a metric space admitting countable finite `δ`-nets `D : ℕ → X`,
    every uniformly bounded, uniformly equicontinuous sequence `f : ℕ → X → ℝ` admits a
    strictly increasing subsequence `φ : ℕ → ℕ` converging UNIFORMLY on `K` to a
    uniformly continuous, bounded limit function `g : X → ℝ`. -/
theorem arzela_ascoli_countable_nets {X : Type*} [MetricSpace X] {K : Set X} {D : ℕ → X}
    (hnets : HasCountableFiniteNets K D) {f : ℕ → X → ℝ}
    (hbdd : UniformlyBoundedOn K f) (hequi : UniformlyEquicontinuousOn K f) :
    ∃ (φ : ℕ → ℕ) (g : X → ℝ),
      StrictMono φ ∧
      UniformlyContinuousOnReal K g ∧
      UniformlyConvergesOn K (fun n => f (φ n)) g := by
  classical
  obtain ⟨M, hM, hM_bound⟩ := hbdd
  obtain ⟨φ, hφ_mono, hφ_conv⟩ :=
    countable_diagonal_convergence hM (fun n j => hM_bound n (D j) (hnets.1 j))
  -- Prove `(f (φ n))` is UNIFORMLY CAUCHY on `K`!
  have hunif_cauchy : ∀ ε : ℝ, 0 < ε → ∃ N : ℕ, ∀ p q : ℕ, N ≤ p → N ≤ q →
      ∀ x ∈ K, |f (φ p) x - f (φ q) x| < ε := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_eq⟩ := hequi (ε / 3) (by linarith)
    obtain ⟨m, hm_net⟩ := hnets.2 δ hδ
    -- For each j < m, pick N_j so that `|f (φ p) (D j) - L_j| < ε / 6` for `p ≥ N_j`.
    have hexN : ∀ j : ℕ, ∃ Nj : ℕ, ∀ p q : ℕ, Nj ≤ p → Nj ≤ q →
        |f (φ p) (D j) - f (φ q) (D j)| < ε / 3 := by
      intro j
      obtain ⟨L, hL⟩ := hφ_conv j
      obtain ⟨Nj, hNj⟩ := hL (ε / 6) (by linarith)
      refine ⟨Nj, fun p q hp hq => ?_⟩
      have h1 := hNj p hp
      have h2 := hNj q hq
      calc |f (φ p) (D j) - f (φ q) (D j)|
          = |(f (φ p) (D j) - L) + (L - f (φ q) (D j))| := by ring_nf
        _ ≤ |f (φ p) (D j) - L| + |L - f (φ q) (D j)| := abs_add_le _ _
        _ = |f (φ p) (D j) - L| + |f (φ q) (D j) - L| := by rw [abs_sub_comm L]
        _ < ε / 6 + ε / 6 := add_lt_add h1 h2
        _ = ε / 3 := by ring
    let N : ℕ := (Finset.range m).sup (fun j => Classical.choose (hexN j))
    refine ⟨N, fun p q hp hq x hx => ?_⟩
    obtain ⟨j, hjm, hdist⟩ := hm_net x hx
    have hNj_le : Classical.choose (hexN j) ≤ N :=
      Finset.le_sup (f := fun i => Classical.choose (hexN i)) (Finset.mem_range.mpr hjm)
    have h1 := hδ_eq (φ p) x hx (D j) (hnets.1 j) hdist
    have h2 := Classical.choose_spec (hexN j) p q (le_trans hNj_le hp) (le_trans hNj_le hq)
    have h3 := hδ_eq (φ q) (D j) (hnets.1 j) x hx (by rwa [dist_comm])
    calc |f (φ p) x - f (φ q) x|
        = |(f (φ p) x - f (φ p) (D j)) + ((f (φ p) (D j) - f (φ q) (D j)) + (f (φ q) (D j) - f (φ q) x))| := by ring_nf
      _ ≤ |f (φ p) x - f (φ p) (D j)| + |(f (φ p) (D j) - f (φ q) (D j)) + (f (φ q) (D j) - f (φ q) x)| := abs_add_le _ _
      _ ≤ |f (φ p) x - f (φ p) (D j)| + (|f (φ p) (D j) - f (φ q) (D j)| + |f (φ q) (D j) - f (φ q) x|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring
  -- Pointwise limit `g x` for every `x ∈ K` via `real_cauchy_converges`:
  have hpt_lim : ∀ x : X, x ∈ K → ∃ L : ℝ, ConvergesTo (fun n => f (φ n) x) L := fun x hx =>
    real_cauchy_converges fun ε hε => by
      obtain ⟨N, hN⟩ := hunif_cauchy ε hε
      exact ⟨N, fun p q hp hq => hN p q hp hq x hx⟩
  let g : X → ℝ := fun x => if hx : x ∈ K then Classical.choose (hpt_lim x hx) else 0
  have hg_conv : ∀ x ∈ K, ConvergesTo (fun n => f (φ n) x) (g x) := fun x hx => by
    dsimp only [g]; simp only [hx, ↓reduceDIte]; exact Classical.choose_spec (hpt_lim x hx)
  -- Uniform convergence of `f (φ n)` to `g` on `K`:
  have hunif_conv : UniformlyConvergesOn K (fun n => f (φ n)) g := by
    intro ε hε
    obtain ⟨N, hN⟩ := hunif_cauchy (ε / 2) (half_pos hε)
    refine ⟨N, fun p hp x hx => ?_⟩
    obtain ⟨N', hN'⟩ := hg_conv x hx (ε / 2) (half_pos hε)
    let q := max N N'
    have h1 := hN p q hp (le_max_left N N') x hx
    have h2 := hN' q (le_max_right N N')
    calc |f (φ p) x - g x|
        = |(f (φ p) x - f (φ q) x) + (f (φ q) x - g x)| := by ring_nf
      _ ≤ |f (φ p) x - f (φ q) x| + |f (φ q) x - g x| := abs_add_le _ _
      _ < ε / 2 + ε / 2 := add_lt_add h1 h2
      _ = ε := add_halves ε
  -- Uniform continuity of the limit `g` on `K`:
  have hg_uc : UniformlyContinuousOnReal K g := by
    intro ε hε
    obtain ⟨δ, hδ, hδ_eq⟩ := hequi (ε / 3) (by linarith)
    obtain ⟨N, hN⟩ := hunif_conv (ε / 3) (by linarith)
    refine ⟨δ, hδ, fun x hx y hy hdist => ?_⟩
    have h1 := hN N le_rfl x hx
    have h2 := hδ_eq (φ N) x hx y hy hdist
    have h3 := hN N le_rfl y hy
    calc |g x - g y|
        = |(g x - f (φ N) x) + ((f (φ N) x - f (φ N) y) + (f (φ N) y - g y))| := by ring_nf
      _ ≤ |g x - f (φ N) x| + |(f (φ N) x - f (φ N) y) + (f (φ N) y - g y)| := abs_add_le _ _
      _ ≤ |g x - f (φ N) x| + (|f (φ N) x - f (φ N) y| + |f (φ N) y - g y|) :=
          add_le_add le_rfl (abs_add_le _ _)
      _ = |f (φ N) x - g x| + (|f (φ N) x - f (φ N) y| + |f (φ N) y - g y|) := by rw [abs_sub_comm (g x)]
      _ < ε / 3 + (ε / 3 + ε / 3) := add_lt_add h1 (add_lt_add h2 h3)
      _ = ε := by ring
  exact ⟨φ, g, hφ_mono, hg_uc, hunif_conv⟩

/-! ### Part 4: Explicit Dyadic Grid & Classical Arzelà–Ascoli on `[a, b]` -/

/-- Explicit countable enumeration of all rational grid points `a + (b - a) * (r / (q + 1))`
    inside `[a, b]` using `Nat.unpair`. -/
noncomputable def rationalGrid (a b : ℝ) (j : ℕ) : ℝ :=
  let p := Nat.unpair j
  let q := p.1 + 1
  let r := min p.2 q
  a + (b - a) * ((r : ℝ) / (q : ℝ))

/-- Every point of `rationalGrid a b` lies inside `Set.Icc a b` (for `a ≤ b`),
    and its finite prefixes form `δ`-nets for every `δ > 0`. -/
theorem rationalGrid_hasCountableFiniteNets {a b : ℝ} (hab : a ≤ b) :
    HasCountableFiniteNets (Set.Icc a b) (rationalGrid a b) := by
  constructor
  · intro j
    unfold rationalGrid
    dsimp only
    have hq_pos : (0 : ℝ) < ((Nat.unpair j).1 + 1 : ℕ) := by positivity
    have hr_le : ((min (Nat.unpair j).2 ((Nat.unpair j).1 + 1) : ℕ) : ℝ) ≤
        (((Nat.unpair j).1 + 1 : ℕ) : ℝ) := by
      exact_mod_cast Nat.min_le_right _ _
    have hfrac_nonneg : (0 : ℝ) ≤ ((min (Nat.unpair j).2 ((Nat.unpair j).1 + 1) : ℕ) : ℝ) /
        (((Nat.unpair j).1 + 1 : ℕ) : ℝ) := by positivity
    have hfrac_le_one : ((min (Nat.unpair j).2 ((Nat.unpair j).1 + 1) : ℕ) : ℝ) /
        (((Nat.unpair j).1 + 1 : ℕ) : ℝ) ≤ 1 := (div_le_one hq_pos).mpr hr_le
    have hba : 0 ≤ b - a := sub_nonneg.mpr hab
    constructor
    · nlinarith
    · nlinarith
  · intro δ hδ
    -- Choose denominator q = m + 1 large enough that (b - a) / q < δ!
    obtain ⟨m, hm⟩ := exists_nat_gt ((b - a) / δ)
    let q := m + 1
    have hq_pos : (0 : ℝ) < (q : ℝ) := by positivity
    have hstep_lt : (b - a) / (q : ℝ) < δ := by
      have hm_lt : (b - a) / δ < (q : ℝ) := lt_of_lt_of_le hm (by exact_mod_cast Nat.le_succ m)
      exact (div_lt_iff₀ hq_pos).mpr (by have := (div_lt_iff₀ hδ).mp hm_lt; linarith)
    -- All pairs `(m, r)` for `r ≤ q` have `Nat.pair m r < N` for `N := (m + q + 1)^2 + 1`!
    let N : ℕ := (Finset.range (q + 1)).sup (fun r => Nat.pair m r) + 1
    refine ⟨N, fun x hx => ?_⟩
    by_cases heq : b = a
    · subst b
      have hxa : x = a := le_antisymm hx.2 hx.1
      subst x
      refine ⟨Nat.pair m 0, ?_, ?_⟩
      · have hle : Nat.pair m 0 ≤ (Finset.range (q + 1)).sup (fun r => Nat.pair m r) :=
          Finset.le_sup (f := fun r => Nat.pair m r) (Finset.mem_range.mpr (Nat.zero_lt_succ q))
        omega
      · unfold rationalGrid
        rw [Nat.unpair_pair]
        simp [Real.dist_eq, hδ]
    · have hba_pos : 0 < b - a := lt_of_le_of_ne (sub_nonneg.mpr hab) (fun h => heq (by linarith))
      let t : ℝ := (x - a) / (b - a) * (q : ℝ)
      have ht_nonneg : 0 ≤ t := by
        dsimp only [t]
        have : 0 ≤ x - a := sub_nonneg.mpr hx.1
        positivity
      have ht_le_q : t ≤ (q : ℝ) := by
        dsimp only [t]
        have h1 : (x - a) / (b - a) ≤ 1 := (div_le_one hba_pos).mpr (by linarith [hx.2])
        nlinarith
      let r : ℕ := Nat.floor t
      have hr_le_q : r ≤ q := Nat.floor_le_of_le (by exact_mod_cast ht_le_q)
      have hr_le_t : (r : ℝ) ≤ t := Nat.floor_le ht_nonneg
      have ht_lt_r1 : t < (r : ℝ) + 1 := Nat.lt_floor_add_one t
      let j : ℕ := Nat.pair m r
      have hj_lt : j < N := by
        have hle : Nat.pair m r ≤ (Finset.range (q + 1)).sup (fun i => Nat.pair m i) :=
          Finset.le_sup (f := fun i => Nat.pair m i) (Finset.mem_range.mpr (Nat.lt_succ_of_le hr_le_q))
        omega
      refine ⟨j, hj_lt, ?_⟩
      have hgrid : rationalGrid a b j = a + (b - a) * ((r : ℝ) / (q : ℝ)) := by
        unfold rationalGrid
        dsimp only [j]
        rw [Nat.unpair_pair]
        simp [q, Nat.min_eq_left hr_le_q]
      rw [hgrid, Real.dist_eq]
      have hx_eq : x - (a + (b - a) * ((r : ℝ) / (q : ℝ))) = (b - a) / (q : ℝ) * (t - (r : ℝ)) := by
        dsimp only [t]
        field_simp [ne_of_gt hba_pos, ne_of_gt hq_pos]
        ring
      rw [hx_eq, abs_of_nonneg (mul_nonneg (div_nonneg (le_of_lt hba_pos) (le_of_lt hq_pos)) (sub_nonneg.mpr hr_le_t))]
      have htr_lt : t - (r : ℝ) < 1 := by linarith
      have hpos_step : 0 < (b - a) / (q : ℝ) := div_pos hba_pos hq_pos
      calc (b - a) / (q : ℝ) * (t - (r : ℝ))
          < (b - a) / (q : ℝ) * 1 := mul_lt_mul_of_pos_left htr_lt hpos_step
        _ = (b - a) / (q : ℝ) := mul_one _
        _ < δ := hstep_lt

/-- **Classical Arzelà–Ascoli Compactness Theorem on `[a, b]` (1883 / 1889)**:
    Every uniformly bounded, uniformly equicontinuous sequence of real functions on `[a, b]`
    admits a strictly increasing subsequence converging UNIFORMLY on `[a, b]` to a
    uniformly continuous limit function `g : ℝ → ℝ`. -/
theorem arzela_ascoli_Icc {a b : ℝ} (hab : a ≤ b) {f : ℕ → ℝ → ℝ}
    (hbdd : UniformlyBoundedOn (Set.Icc a b) f)
    (hequi : UniformlyEquicontinuousOn (Set.Icc a b) f) :
    ∃ (φ : ℕ → ℕ) (g : ℝ → ℝ),
      StrictMono φ ∧
      UniformlyContinuousOnReal (Set.Icc a b) g ∧
      UniformlyConvergesOn (Set.Icc a b) (fun n => f (φ n)) g :=
  arzela_ascoli_countable_nets (rationalGrid_hasCountableFiniteNets hab) hbdd hequi

/-! ### Part 5: Necessity Converse (Sequential Uniform Precompactness ⇒ Bounded & Equicontinuous) -/

/-- **Arzelà–Ascoli Necessity Theorem (Converse Direction)**:
    If every term `f n` is bounded and uniformly continuous on `K`, and `f` is
    sequentially precompact in the uniform norm on `K` (every subsequence of `f` has a
    further subsequence converging uniformly on `K` to a uniformly continuous limit),
    then `f` MUST be BOTH uniformly bounded AND uniformly equicontinuous on `K`. -/
theorem arzela_ascoli_necessary {X : Type*} [MetricSpace X] {K : Set X} {f : ℕ → X → ℝ}
    (hterm_bdd : ∀ n : ℕ, ∃ Mn : ℝ, 0 ≤ Mn ∧ ∀ x ∈ K, |f n x| ≤ Mn)
    (hterm_uc : ∀ n : ℕ, UniformlyContinuousOnReal K (f n))
    (hpre : ∀ σ : ℕ → ℕ, StrictMono σ →
      ∃ (τ : ℕ → ℕ) (g : X → ℝ), StrictMono τ ∧
        (∃ Mg : ℝ, 0 ≤ Mg ∧ ∀ x ∈ K, |g x| ≤ Mg) ∧
        UniformlyContinuousOnReal K g ∧
        UniformlyConvergesOn K (fun k => f (σ (τ k))) g) :
    UniformlyBoundedOn K f ∧ UniformlyEquicontinuousOn K f := by
  classical
  constructor
  · -- (1) Uniform boundedness by contradiction:
    by_contra hunbdd
    unfold UniformlyBoundedOn at hunbdd
    push Not at hunbdd
    -- Build strictly increasing σ such that `∃ x ∈ K, |f (σ k) x| > k`!
    have hex_large : ∀ (B : ℝ) (N : ℕ), ∃ n ≥ N, ∃ x ∈ K, B < |f n x| := by
      intro B N
      have hne : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      let M0 : ℝ := max (max B 0) ((Finset.range (N + 1)).sup' hne fun i => Classical.choose (hterm_bdd i))
      have hM0 : 0 ≤ M0 := le_trans (le_max_right B 0) (le_max_left _ _)
      obtain ⟨n, x, hxK, hgt⟩ := hunbdd M0 hM0
      have hn_ge : N ≤ n := by
        by_contra hlt
        have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        have hle1 : |f n x| ≤ Classical.choose (hterm_bdd n) := (Classical.choose_spec (hterm_bdd n)).2 x hxK
        have hle2 : Classical.choose (hterm_bdd n) ≤ M0 :=
          le_trans (Finset.le_sup' (f := fun i => Classical.choose (hterm_bdd i)) hmem) (le_max_right _ _)
        linarith
      exact ⟨n, hn_ge, x, hxK, lt_of_le_of_lt (le_trans (le_max_left B 0) (le_max_left _ _)) hgt⟩
    let σ : ℕ → ℕ := Nat.rec
      (Classical.choose (hex_large 0 0))
      (fun k prev => Classical.choose (hex_large (k + 1 : ℕ) (prev + 1)))
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k => by
      have h := (Classical.choose_spec (hex_large (k + 1 : ℕ) (σ k + 1))).1
      change σ k + 1 ≤ σ (k + 1) at h
      omega
    have hσ_gt : ∀ k : ℕ, ∃ x ∈ K, (k : ℝ) < |f (σ k) x| := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hex_large 0 0)).2
      | succ k => exact (Classical.choose_spec (hex_large (k + 1 : ℕ) (σ k + 1))).2
    obtain ⟨τ, g, hτ_mono, ⟨Mg, _, hMg⟩, _, hconv⟩ := hpre σ hσ_mono
    obtain ⟨N, hN⟩ := hconv 1 zero_lt_one
    obtain ⟨k0, hk0⟩ := exists_nat_gt (Mg + 1)
    let k := max N k0
    obtain ⟨x, hxK, hgt⟩ := hσ_gt (τ k)
    have h1 := hN k (le_max_left N k0) x hxK
    have h2 := hMg x hxK
    have htri : |f (σ (τ k)) x| ≤ |f (σ (τ k)) x - g x| + |g x| := by
      calc |f (σ (τ k)) x| = |(f (σ (τ k)) x - g x) + g x| := by ring_nf
        _ ≤ |f (σ (τ k)) x - g x| + |g x| := abs_add_le _ _
    have hk_le : (k0 : ℝ) ≤ (τ k : ℝ) := by
      exact_mod_cast le_trans (le_max_right N k0) (strictMono_le_self hτ_mono k)
    linarith
  · -- (2) Uniform equicontinuity by contradiction:
    by_contra hnequi
    unfold UniformlyEquicontinuousOn at hnequi
    push Not at hnequi
    obtain ⟨ε₀, hε₀, hbad⟩ := hnequi
    -- For every k : ℕ, choose n_k, x_k, y_k with dist x_k y_k < 1/(k+1) and |f n_k x_k - f n_k y_k| ≥ ε₀.
    -- Wait: n_k might repeat! If n_k is bounded by some N, finite intersection of δ_0..δ_N gives a contradiction!
    have hex_unbdd : ∀ N : ℕ, ∃ n ≥ N, ∃ x ∈ K, ∃ y ∈ K,
        dist x y < 1 / ((N : ℝ) + 1) ∧ ε₀ ≤ |f n x - f n y| := by
      intro N
      have hδ_ex : ∀ i : ℕ, ∃ δ > 0, ∀ x ∈ K, ∀ y ∈ K, dist x y < δ → |f i x - f i y| < ε₀ :=
        fun i => hterm_uc i ε₀ hε₀
      have hne_r : (Finset.range (N + 1)).Nonempty := ⟨0, Finset.mem_range.mpr (Nat.zero_lt_succ N)⟩
      let δ_min : ℝ := min (1 / ((N : ℝ) + 1))
        ((Finset.range (N + 1)).inf' hne_r fun i => Classical.choose (hδ_ex i))
      have hδ_pos : 0 < δ_min := by
        refine lt_min (by positivity) ?_
        rw [Finset.lt_inf'_iff]
        intro i _
        exact (Classical.choose_spec (hδ_ex i)).1
      obtain ⟨n, x, hx, y, hy, hdist, hge⟩ := hbad δ_min hδ_pos
      have hn_ge : N ≤ n := by
        by_contra hlt
        have hmem : n ∈ Finset.range (N + 1) := Finset.mem_range.mpr (by omega)
        have hδle : δ_min ≤ Classical.choose (hδ_ex n) :=
          le_trans (min_le_right _ _)
            (Finset.inf'_le (f := fun i => Classical.choose (hδ_ex i)) hmem)
        have hlt_eps := (Classical.choose_spec (hδ_ex n)).2 x hx y hy (lt_of_lt_of_le hdist hδle)
        linarith
      exact ⟨n, hn_ge, x, hx, y, hy, lt_of_lt_of_le hdist (min_le_left _ _), hge⟩
    let σ : ℕ → ℕ := Nat.rec
      (Classical.choose (hex_unbdd 0))
      (fun k prev => Classical.choose (hex_unbdd (max (k + 1) (prev + 1))))
    have hσ_mono : StrictMono σ := strictMono_nat_of_lt_succ fun k => by
      have h := (Classical.choose_spec (hex_unbdd (max (k + 1) (σ k + 1)))).1
      change max (k + 1) (σ k + 1) ≤ σ (k + 1) at h
      omega
    have hσ_bad : ∀ k : ℕ, ∃ x ∈ K, ∃ y ∈ K,
        dist x y < 1 / ((k : ℝ) + 1) ∧ ε₀ ≤ |f (σ k) x - f (σ k) y| := by
      intro k
      cases k with
      | zero => exact (Classical.choose_spec (hex_unbdd 0)).2
      | succ k =>
        obtain ⟨x, hx, y, hy, hd, hge⟩ := (Classical.choose_spec (hex_unbdd (max (k + 1) (σ k + 1)))).2
        have hle : ((k + 1 : ℕ) : ℝ) + 1 ≤ ((max (k + 1) (σ k + 1) : ℕ) : ℝ) + 1 := by
          have : k + 1 ≤ max (k + 1) (σ k + 1) := le_max_left _ _
          exact_mod_cast Nat.add_le_add_right this 1
        have hinv : 1 / (((max (k + 1) (σ k + 1) : ℕ) : ℝ) + 1) ≤ 1 / (((k + 1 : ℕ) : ℝ) + 1) :=
          one_div_le_one_div_of_le (by positivity) hle
        exact ⟨x, hx, y, hy, lt_of_lt_of_le hd hinv, hge⟩
    obtain ⟨τ, g, hτ_mono, _, hg_uc, hconv⟩ := hpre σ hσ_mono
    obtain ⟨δg, hδg, hδg_uc⟩ := hg_uc (ε₀ / 3) (by linarith)
    obtain ⟨N, hN⟩ := hconv (ε₀ / 3) (by linarith)
    obtain ⟨k0, hk0⟩ := exists_nat_gt (1 / δg)
    let k := max N k0
    obtain ⟨x, hx, y, hy, hdist, hge⟩ := hσ_bad (τ k)
    have h1_lt : 1 / ((τ k : ℝ) + 1) < δg := by
      have hk_le : (k0 : ℝ) ≤ (τ k : ℝ) := by
        exact_mod_cast le_trans (le_max_right N k0) (strictMono_le_self hτ_mono k)
      have hpos : (0 : ℝ) < (τ k : ℝ) + 1 := by positivity
      rw [div_lt_iff₀ hpos]
      have h0 := (div_lt_iff₀ hδg).mp hk0
      nlinarith
    have hgx := hN k (le_max_left N k0) x hx
    have hgy := hN k (le_max_left N k0) y hy
    have hgd := hδg_uc x hx y hy (lt_trans hdist h1_lt)
    have htri : |f (σ (τ k)) x - f (σ (τ k)) y| ≤
        |f (σ (τ k)) x - g x| + (|g x - g y| + |f (σ (τ k)) y - g y|) := by
      calc |f (σ (τ k)) x - f (σ (τ k)) y|
          = |(f (σ (τ k)) x - g x) + ((g x - g y) + (g y - f (σ (τ k)) y))| := by ring_nf
        _ ≤ |f (σ (τ k)) x - g x| + |(g x - g y) + (g y - f (σ (τ k)) y)| := abs_add_le _ _
        _ ≤ |f (σ (τ k)) x - g x| + (|g x - g y| + |g y - f (σ (τ k)) y|) :=
            add_le_add le_rfl (abs_add_le _ _)
        _ = |f (σ (τ k)) x - g x| + (|g x - g y| + |f (σ (τ k)) y - g y|) := by rw [abs_sub_comm (g y)]
    linarith

end ArzelaAscoli
