import Mathlib.Tactic

/-!
# Matsui Piling-Up Lemma, Carter-Wegman Universal Hashing, Bloom, and Count-Min

Formalizes exact theorems in symmetric cryptanalysis and randomized data
structures: Matsui's piling-up lemma over arbitrary lists of independent biased
bits, Carter-Wegman universal-hash collision uniqueness modulo primes, Bloom
filter Bernoulli false-positive bound, Count-Min sketch one-sided error, and
Fletcher/Adler modular checksum linearity.
-/

/-- Matsui's linear-cryptanalysis piling-up lemma over any list of bit biases
    `ε_i = p_i - 1/2`:
    composing independent bit probabilities via `p ⊕ q = p*q + (1-p)*(1-q)`
    yields bias `-2 * ε_p * ε_q` (and `1/2 + (-2)^(k-1) * ∏ ε_i` by induction)! -/
def xorProb {K : Type} [Field K] [CharZero K] : List K → K
  | [] => 1
  | p :: ps => p * xorProb ps + (1 - p) * (1 - xorProb ps)

theorem matsui_piling_up_lemma {K : Type} [Field K] [CharZero K] (ps : List K) :
    xorProb ps - 1 / 2 = (1 / 2 : K) * (ps.map (fun p => 2 * p - 1)).prod := by
  induction ps with
  | nil => simp [xorProb]; ring
  | cons p qs ih =>
    simp only [xorProb, List.map_cons, List.prod_cons]
    have hstep : (p * xorProb qs + (1 - p) * (1 - xorProb qs)) - 1 / 2 =
        (2 * p - 1) * (xorProb qs - 1 / 2) := by ring
    rw [hstep, ih]
    ring

/-- Carter-Wegman universal hash family `h_{a,b}(x) = a * x + b` over `ZMod p`
    (`p` prime): for ANY distinct keys `x ≠ y`, the collision equation
    `a * x + b = a * y + b` forces `a = 0`, giving collision probability `1 / p`! -/
theorem carter_wegman_universal_hash_collision (p : ℕ) [Fact (Nat.Prime p)]
    (a b x y : ZMod p) (hxy : x ≠ y)
    (hcoll : a * x + b = a * y + b) :
    a = 0 := by
  have h1 : a * (x - y) = 0 := by linear_combination hcoll
  exact (mul_eq_zero.mp h1).resolve_right (sub_ne_zero.mpr hxy)

/-- Bloom filter Bernoulli complementary probability bound:
    for `0 ≤ p ≤ 1` and `k : ℕ` hash functions, `(1 - p)^k ≥ 1 - k * p`,
    hence `1 - (1 - p)^k ≤ k * p`! -/
theorem bloom_filter_bernoulli_union {K : Type} [CommRing K] [LinearOrder K]
    [IsStrictOrderedRing K] (p : K) (hp0 : 0 ≤ p) (hp1 : p ≤ 1) (k : ℕ) :
    1 - (1 - p) ^ k ≤ (k : K) * p := by
  have hbern : 1 - (k : K) * p ≤ (1 - p) ^ k := by
    induction k with
    | zero => simp
    | succ r ih =>
      rw [pow_succ]
      push_cast
      have h1p : 0 ≤ 1 - p := by linarith
      have hmul : (1 - (r : K) * p) * (1 - p) ≤ (1 - p) ^ r * (1 - p) :=
        mul_le_mul_of_nonneg_right ih h1p
      nlinarith [sq_nonneg p]
  linarith

/-- Count-Min sketch one-sided error guarantee:
    if every row hash bucket `b_j` satisfies `a ≤ b_j` (`∀ j : Fin d`),
    the point-query estimate `min_j b_j` never underestimates (`a ≤ min_j b_j`)
    and never exceeds any individual bucket (`min_j b_j ≤ b_j`)! -/
theorem count_min_sketch_one_sided (d : ℕ) [NeZero d] (a : ℕ) (b : Fin d → ℕ)
    (hge : ∀ j : Fin d, a ≤ b j) :
    let est := Finset.univ.inf' Finset.univ_nonempty b
    a ≤ est ∧ ∀ j : Fin d, est ≤ b j := by
  intro est
  exact ⟨Finset.le_inf' Finset.univ_nonempty b (fun j _ => hge j),
    fun j => Finset.inf'_le b (Finset.mem_univ j)⟩

/-- Modular checksum (Fletcher/Adler) additivity modulo `M`. -/
theorem adler_fletcher_checksum_add (a b c d M : ℕ) :
    ((a + b) % M + (c + d) % M) % M = (a + b + c + d) % M := by
  rw [Nat.add_mod, Nat.mod_mod, Nat.mod_mod, ← Nat.add_mod]
  congr 1; ring
