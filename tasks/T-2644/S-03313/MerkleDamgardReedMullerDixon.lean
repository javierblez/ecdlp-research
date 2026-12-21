import Mathlib

/-!
# Merkle-Damgård (CRYPTO 1989) Collision-Resistance Preservation,
# Reed-Muller / Plotkin `(u | u + v)` Distance Doubling, &
# Dixon (1981) Congruence-of-Squares Factoring in Lean 4 + Mathlib

Self-contained machine-checked formalization of three classical cryptographic, coding-theory,
and computational number-theory theorems:

1. **Merkle-Damgård (CRYPTO 1989) Collision-Resistance Preservation**:
   - Equal-length reduction (`merkle_damgard_equal_len_reduction`): for ANY compression function
     `f : H → M → H` and ANY two distinct equal-length message lists `xs ≠ ys` producing the
     same hash `mdIter f iv xs = mdIter f iv ys`, there exists an explicit compression-function
     collision `(h1, m1) ≠ (h2, m2)` with `f h1 m1 = f h2 m2`.
   - Full strengthened Merkle-Damgård reduction with length-block padding
     (`merkle_damgard_strengthened_reduction`): handles ANY two distinct messages `xs ≠ ys` of
     ARBITRARY (possibly unequal!) lengths, yielding a compression-function collision!

2. **Plotkin `(u | u + v)` Construction (1960) & Reed-Muller `RM(r, m)` Distance Doubling**:
   - Recursive `2^m`-bit vector XOR `pAdd` and Hamming weight `pWeight` over `ZMod 2`.
   - Exact triangle inequality (`pWeight_add_le`) and zero-weight characterization (`pWeight_eq_zero_iff`).
   - **Plotkin Minimum-Distance Theorem (`plotkin_min_distance`)**: for any `(u, v) ≠ (0, 0)`
     with `u ≠ 0 → d1 ≤ pWeight u` and `v ≠ 0 → d2 ≤ pWeight v`,
     `min (2 * d1) d2 ≤ pWeight (u, pAdd u v)`!
   - **Reed-Muller Recurrence (`reed_muller_distance_recurrence`)**:
     `min (2 * 2^(m - r)) (2^(m - (r - 1))) = 2^(m + 1 - r)` for `1 ≤ r ≤ m`!

3. **Dixon's Random Squares (1981) & Quadratic Sieve Congruence-of-Squares Factoring**:
   - **Nontrivial Factor Extraction Theorem (`dixon_congruence_of_squares_factor`)**: for ANY
     modulus `N > 1` and integers `x, y : ℤ` with `(N : ℤ) ∣ (x^2 - y^2)`, `¬ ((N : ℤ) ∣ (x - y))`,
     and `¬ ((N : ℤ) ∣ (x + y))`, `g = Nat.gcd (Int.natAbs (x - y)) N` is a STRICTLY NONTRIVIAL
     PROPER FACTOR of `N`: `1 < g ∧ g < N ∧ g ∣ N`!

No `sorry`, no custom axioms, no `native_decide`, no macros, no `#commands`.
-/

namespace MDRMDixon

/-! ### Section 1: Merkle-Damgård (CRYPTO 1989) Collision-Resistance Preservation -/

/-- Iterated Merkle-Damgård compression (head block compressed last, i.e., `xs` in reverse order
    so `b :: bs` compresses prefix `bs` then final block `b`). -/
def mdIter {H M : Type*} (f : H → M → H) (iv : H) : List M → H
  | [] => iv
  | b :: bs => f (mdIter f iv bs) b

/-- **Merkle-Damgård Equal-Length Collision Reduction**:
    any collision `mdIter f iv xs = mdIter f iv ys` between two distinct equal-length block
    lists `xs ≠ ys` (`xs.length = ys.length`) yields an explicit compression-function collision
    `∃ h1 m1 h2 m2, (h1, m1) ≠ (h2, m2) ∧ f h1 m1 = f h2 m2`. -/
theorem merkle_damgard_equal_len_reduction {H M : Type*} (f : H → M → H) (iv : H) :
    ∀ (xs ys : List M), xs.length = ys.length → xs ≠ ys →
      mdIter f iv xs = mdIter f iv ys →
      ∃ h1 m1 h2 m2, (h1, m1) ≠ (h2, m2) ∧ f h1 m1 = f h2 m2
  | [], [], _, hne, _ => absurd rfl hne
  | [], _ :: _, hlen, _, _ => absurd hlen (by simp)
  | _ :: _, [], hlen, _, _ => absurd hlen (by simp)
  | a :: as, b :: bs, hlen, hne, hcoll => by
    simp only [mdIter] at hcoll
    by_cases hpair : (mdIter f iv as, a) = (mdIter f iv bs, b)
    · have hprev : mdIter f iv as = mdIter f iv bs := congrArg Prod.fst hpair
      have hab : a = b := congrArg Prod.snd hpair
      have htail_ne : as ≠ bs := by
        intro heq
        exact hne (by rw [hab, heq])
      have htail_len : as.length = bs.length := Nat.succ.inj hlen
      exact merkle_damgard_equal_len_reduction f iv as bs htail_len htail_ne hprev
    · exact ⟨mdIter f iv as, a, mdIter f iv bs, b, hpair, hcoll⟩

/-- **Strengthened Merkle-Damgård Collision-Resistance Preservation (CRYPTO 1989)**:
    with injective length-block padding `lenBlock : ℕ → M` (`mdPad f iv xs = f (mdIter f iv xs) (lenBlock xs.length)`),
    ANY collision between two distinct messages `xs ≠ ys` of ARBITRARY (possibly unequal!) lengths
    yields an explicit compression-function collision! -/
theorem merkle_damgard_strengthened_reduction {H M : Type*} (f : H → M → H) (iv : H)
    (lenBlock : ℕ → M) (hlen_inj : Function.Injective lenBlock)
    (xs ys : List M) (hne : xs ≠ ys)
    (hcoll : f (mdIter f iv xs) (lenBlock xs.length) =
             f (mdIter f iv ys) (lenBlock ys.length)) :
    ∃ h1 m1 h2 m2, (h1, m1) ≠ (h2, m2) ∧ f h1 m1 = f h2 m2 := by
  by_cases hlen : xs.length = ys.length
  · by_cases hpre : mdIter f iv xs = mdIter f iv ys
    · exact merkle_damgard_equal_len_reduction f iv xs ys hlen hne hpre
    · refine ⟨mdIter f iv xs, lenBlock xs.length, mdIter f iv ys, lenBlock ys.length, ?_, hcoll⟩
      intro heq
      exact hpre (congrArg Prod.fst heq)
  · refine ⟨mdIter f iv xs, lenBlock xs.length, mdIter f iv ys, lenBlock ys.length, ?_, hcoll⟩
    intro heq
    exact hlen (hlen_inj (congrArg Prod.snd heq))

/-! ### Section 2: Plotkin `(u | u + v)` & Reed-Muller `RM(r, m)` Distance Doubling -/

/-- Recursive `2^m`-bit binary vector over `ZMod 2`. -/
abbrev PlotkinVec : ℕ → Type
  | 0 => ZMod 2
  | m + 1 => PlotkinVec m × PlotkinVec m

/-- Zero vector in `PlotkinVec m`. -/
def pZero : ∀ {m : ℕ}, PlotkinVec m
  | 0 => 0
  | _ + 1 => (pZero, pZero)

/-- Componentwise XOR addition on `PlotkinVec m`. -/
def pAdd : ∀ {m : ℕ}, PlotkinVec m → PlotkinVec m → PlotkinVec m
  | 0, a, b => a + b
  | _ + 1, (a1, a2), (b1, b2) => (pAdd a1 b1, pAdd a2 b2)

/-- Recursive Hamming weight on `PlotkinVec m`. -/
def pWeight : ∀ {m : ℕ}, PlotkinVec m → ℕ
  | 0, a => if a = 0 then 0 else 1
  | _ + 1, (a1, a2) => pWeight a1 + pWeight a2

private lemma pAdd_zero_right : ∀ {m : ℕ} (a : PlotkinVec m), pAdd a pZero = a
  | 0, a => add_zero a
  | _ + 1, (a1, a2) => by
    simp only [pZero, pAdd]
    exact Prod.ext (pAdd_zero_right a1) (pAdd_zero_right a2)

private lemma zmod2_self_cancel (a b : ZMod 2) : a + (a + b) = b := by
  fin_cases a <;> fin_cases b <;> rfl

private lemma zmod2_wt_add_le (a b : ZMod 2) :
    (if a + b = 0 then 0 else 1) ≤ (if a = 0 then 0 else 1) + (if b = 0 then 0 else 1) := by
  by_cases ha : a = 0 <;> by_cases hb : b = 0 <;> simp only [ha, hb, add_zero, zero_add, ↓reduceIte]
  · exact le_refl 0
  · exact le_refl 1
  · exact le_refl 1
  · split_ifs <;> omega

private lemma pAdd_self_cancel : ∀ {m : ℕ} (a b : PlotkinVec m), pAdd a (pAdd a b) = b
  | 0, a, b => zmod2_self_cancel a b
  | _ + 1, (a1, a2), (b1, b2) => by
    simp only [pAdd]
    exact Prod.ext (pAdd_self_cancel a1 b1) (pAdd_self_cancel a2 b2)

/-- **Recursive Hamming Weight Triangle Inequality on `PlotkinVec m`**. -/
theorem pWeight_add_le : ∀ {m : ℕ} (a b : PlotkinVec m),
    pWeight (pAdd a b) ≤ pWeight a + pWeight b
  | 0, a, b => zmod2_wt_add_le a b
  | _ + 1, (a1, a2), (b1, b2) => by
    simp only [pAdd, pWeight]
    have h1 := pWeight_add_le a1 b1
    have h2 := pWeight_add_le a2 b2
    omega

/-- **Plotkin `(u | u + v)` Minimum-Distance Theorem (1960)**:
    for ANY `(u, v) : PlotkinVec m × PlotkinVec m` not both zero, if `u ≠ pZero → d1 ≤ pWeight u`
    and `v ≠ pZero → d2 ≤ pWeight v`, then the Plotkin codeword `(u, pAdd u v)` has Hamming
    weight at least **`min (2 * d1) d2`**! -/
theorem plotkin_min_distance {m : ℕ} (u v : PlotkinVec m) (d1 d2 : ℕ)
    (hnonzero : u ≠ pZero ∨ v ≠ pZero)
    (hu : u ≠ pZero → d1 ≤ pWeight u)
    (hv : v ≠ pZero → d2 ≤ pWeight v) :
    min (2 * d1) d2 ≤ pWeight (m := m + 1) (u, pAdd u v) := by
  simp only [pWeight]
  by_cases hv0 : v = pZero
  · subst hv0
    have hu_ne : u ≠ pZero := hnonzero.elim id (fun h => absurd rfl h)
    rw [pAdd_zero_right]
    have hd1 := hu hu_ne
    exact le_trans (min_le_left _ _) (by omega)
  · have hd2 := hv hv0
    have htri : pWeight v ≤ pWeight u + pWeight (pAdd u v) := by
      have hv_eq : v = pAdd u (pAdd u v) := (pAdd_self_cancel u v).symm
      conv_lhs => rw [hv_eq]
      exact pWeight_add_le u (pAdd u v)
    exact le_trans (min_le_right _ _) (le_trans hd2 htri)

/-- **Reed-Muller `RM(r, m)` Exact `2^(m - r)` Distance Recurrence**:
    for `1 ≤ r ≤ m`, Plotkin combination of `RM(r, m)` (`d1 = 2^(m - r)`) and `RM(r - 1, m)`
    (`d2 = 2^(m - (r - 1))`) gives exact minimum distance `2^(m + 1 - r)`. -/
theorem reed_muller_distance_recurrence (r m : ℕ) (hr : 1 ≤ r) (hrm : r ≤ m) :
    min (2 * 2 ^ (m - r)) (2 ^ (m - (r - 1))) = 2 ^ (m + 1 - r) := by
  have h1 : m - (r - 1) = (m - r) + 1 := by omega
  have h2 : m + 1 - r = (m - r) + 1 := by omega
  rw [h1, h2, pow_succ', min_self]

/-! ### Section 3: Dixon's Random Squares (1981) Congruence-of-Squares Factoring -/

/-- **Dixon (1981) / Quadratic Sieve Congruence-of-Squares Nontrivial Factor Extraction**:
    for ANY modulus `N > 1` and integers `x, y : ℤ` satisfying:
    - `(N : ℤ) ∣ (x ^ 2 - y ^ 2)` (`x^2 ≡ y^2 mod N`),
    - `¬ ((N : ℤ) ∣ (x - y))` (`x ≢ y mod N`), and
    - `¬ ((N : ℤ) ∣ (x + y))` (`x ≢ -y mod N`),
    `g = Nat.gcd (Int.natAbs (x - y)) N` is GUARANTEED to be a strictly nontrivial proper factor
    of `N`: **`1 < g ∧ g < N ∧ g ∣ N`**! -/
theorem dixon_congruence_of_squares_factor (N : ℕ) (hN : 1 < N) (x y : ℤ)
    (hsq : (N : ℤ) ∣ (x ^ 2 - y ^ 2))
    (hsub : ¬ ((N : ℤ) ∣ (x - y)))
    (hadd : ¬ ((N : ℤ) ∣ (x + y))) :
    let g : ℕ := Nat.gcd (Int.natAbs (x - y)) N
    1 < g ∧ g < N ∧ g ∣ N := by
  intro g
  have hgN : g ∣ N := Nat.gcd_dvd_right (Int.natAbs (x - y)) N
  have hg_pos : 0 < g := Nat.gcd_pos_of_pos_right (Int.natAbs (x - y)) (by omega)
  have hg_le : g ≤ N := Nat.le_of_dvd (by omega) hgN
  have hg_ne_N : g ≠ N := by
    intro heq
    have hdvd_nat : N ∣ Int.natAbs (x - y) := by
      rw [← heq]
      exact Nat.gcd_dvd_left (Int.natAbs (x - y)) N
    exact hsub (Int.natCast_dvd.mpr hdvd_nat)
  have hg_ne_one : g ≠ 1 := by
    intro h1
    have hcop : Nat.Coprime N (Int.natAbs (x - y)) := by
      rw [Nat.coprime_comm]
      exact h1
    have hprod_z : (N : ℤ) ∣ (x - y) * (x + y) := by
      have hfac : x ^ 2 - y ^ 2 = (x - y) * (x + y) := by ring
      rwa [← hfac]
    have hprod_nat : N ∣ Int.natAbs (x - y) * Int.natAbs (x + y) := by
      rw [← Int.natAbs_mul]
      exact Int.natCast_dvd.mp hprod_z
    have hdvd_add : N ∣ Int.natAbs (x + y) := hcop.dvd_of_dvd_mul_left hprod_nat
    exact hadd (Int.natCast_dvd.mpr hdvd_add)
  exact ⟨by omega, by omega, hgN⟩

end MDRMDixon
