import Mathlib

open Finset

/-!
# T-2499 (partial): G6-automorphism-reduced finite-r threshold k-of-m multi-target GGM bound

Over a prime `r`:
* exact `r^(m-k)` cardinality of a k-coordinate-pinned secret fiber in `(ZMod r)^m`;
* exact `r^(m-d)` cardinality of a rank-d linear-collision affine subspace (fiber of a
  surjective linear map `(Fin m → ZMod r) →ₗ (Fin d → ZMod r)`);
* the k=1, m=1 Shoup specialization numerator `1 + C(t+2, 2)`;
* the query-barrier corollary `C(t+m+1,2) ≥ k r → (t+m+1)^2 ≥ 2 k r`.
-/

namespace G6Threshold

variable {r : ℕ} [Fact (Nat.Prime r)]

/-- **Pinned-fiber cardinality**: the set of `n ∈ (ZMod r)^m` with `n_i = c_i` for all
`i ∈ I` has cardinality `r^(m - |I|)`. -/
theorem pinned_card (m : ℕ) (I : Finset (Fin m)) (c : Fin m → ZMod r) :
    (Finset.univ.filter (fun n : Fin m → ZMod r => ∀ i ∈ I, n i = c i)).card
      = r ^ (m - I.card) := by
  have hbij : (Finset.univ.filter (fun n : Fin m → ZMod r => ∀ i ∈ I, n i = c i)).card
      = Fintype.card ({j : Fin m // j ∉ I} → ZMod r) := by
    apply Finset.card_bij (fun n _ j => n j.1)
    · intro n hn
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn ⊢
    · intro n1 h1 n2 h2 h
      funext i
      by_cases hi : i ∈ I
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and] at h1 h2
        rw [h1 i hi, h2 i hi]
      · exact congrFun h ⟨i, hi⟩
    · intro g _
      refine ⟨fun i => if h : i ∈ I then c i else g ⟨i, h⟩, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        intro i hi
        simp [hi]
      · funext j
        simp [j.2]
  rw [hbij, Fintype.card_fun, ZMod.card]
  have hcard : Fintype.card {j : Fin m // j ∉ I} = m - I.card := by
    rw [Fintype.card_subtype_compl]
    simp [Fintype.card_coe]
  rw [hcard]

/-- **Rank-d linear-collision affine subspace**: the fiber `{n | L n = b}` of a surjective
linear map `L : (Fin m → ZMod r) →ₗ (Fin d → ZMod r)` has cardinality `r^(m - d)`. -/
theorem affine_card (m d : ℕ) (L : (Fin m → ZMod r) →ₗ[ZMod r] (Fin d → ZMod r))
    (hL : Function.Surjective L) (b : Fin d → ZMod r) :
    (Finset.univ.filter (fun n : Fin m → ZMod r => L n = b)).card = r ^ (m - d) := by
  obtain ⟨n0, hn0⟩ := hL b
  haveI : Fintype (LinearMap.ker L) := Fintype.ofFinite _
  have hbij : (Finset.univ.filter (fun n : Fin m → ZMod r => L n = b)).card
      = Fintype.card (LinearMap.ker L) := by
    apply Finset.card_bij (fun n hn => (⟨n - n0, by
      simp only [Finset.mem_filter, Finset.mem_univ, true_and] at hn
      show L (n - n0) = 0
      rw [map_sub, hn, hn0, sub_self]⟩ : LinearMap.ker L))
    · intro n hn
      simp
    · intro n1 h1 n2 h2 h
      have hsub : n1 - n0 = n2 - n0 := congrArg Subtype.val h
      exact sub_left_injective hsub
    · intro k _
      refine ⟨k.1 + n0, ?_, ?_⟩
      · simp only [Finset.mem_filter, Finset.mem_univ, true_and]
        have hk : L k.1 = 0 := k.2
        rw [map_add, hk, zero_add, hn0]
      · apply Subtype.ext
        simp
  rw [hbij, Module.card_eq_pow_finrank (K := ZMod r), ZMod.card]
  have hrank : Module.finrank (ZMod r) (LinearMap.ker L) = m - d := by
    have hrn := LinearMap.finrank_range_add_finrank_ker L
    rw [LinearMap.range_eq_top.mpr hL, finrank_top, Module.finrank_fin_fun,
      Module.finrank_fin_fun] at hrn
    omega
  rw [hrank]

/-- **G6 single-target k=1, m=1 specialization**: the G6 numerator
`Σ_{d=0}^{1} 6^d C(M, d)` with `M = C(t + 1 + 1, 2)` equals `1 + 6 * C(t + 2, 2)`. -/
theorem g6_shoup_k1_m1 (t : ℕ) :
    (∑ d ∈ Finset.range (1 + 1), 6 ^ d * Nat.choose (Nat.choose (t + 1 + 1) 2) d)
      = 1 + 6 * Nat.choose (t + 2) 2 := by
  rw [Finset.sum_range_succ, Finset.sum_range_one]
  simp

/-- The G6 threshold numerator `Σ_{d=0}^{k} 6^d C(M, d)`. -/
def g6Num (M k : ℕ) : ℕ := ∑ d ∈ Finset.range (k + 1), 6 ^ d * Nat.choose M d

/-- The G6 threshold bound `(Σ_{d=0}^{k} 6^d C(M, d)) / r^k` as a rational number. -/
noncomputable def g6Bound (r M k : ℕ) : ℚ :=
  (g6Num M k : ℚ) / (r : ℚ) ^ k

/-- **G6 threshold bound is nonnegative**. -/
theorem g6Bound_nonneg (r M k : ℕ) : 0 ≤ g6Bound r M k := by
  unfold g6Bound g6Num
  positivity

/-- **G6 threshold bound monotone in M** (the collision count). -/
theorem g6Bound_mono (r k M M' : ℕ) (h : M ≤ M') : g6Bound r M k ≤ g6Bound r M' k := by
  unfold g6Bound g6Num
  apply div_le_div_of_nonneg_right _ (by positivity)
  have hsum : (∑ d ∈ Finset.range (k + 1), 6 ^ d * Nat.choose M d)
      ≤ ∑ d ∈ Finset.range (k + 1), 6 ^ d * Nat.choose M' d := by
    apply Finset.sum_le_sum
    intro d _
    exact Nat.mul_le_mul_left _ (Nat.choose_le_choose d h)
  exact_mod_cast hsum

/-- **G6 query-barrier corollary**: if the G6 collision count satisfies
`6 * C(t + m + 1, 2) ≥ k * r` with `k ≥ 1`, then `3 * (t + m + 1)^2 ≥ k * r`
(so `t + m = Ω(√(k r))`). -/
theorem query_barrier (t m k : ℕ) (hk : 0 < k)
    (hM : k * r ≤ 6 * Nat.choose (t + m + 1) 2) :
    k * r ≤ 3 * ((t + m + 1) * (t + m + 1)) := by
  have hle : 6 * Nat.choose (t + m + 1) 2 ≤ 3 * ((t + m + 1) * (t + m + 1)) := by
    rw [Nat.choose_two_right]
    have h1 : (t + m + 1) * (t + m + 1 - 1) ≤ (t + m + 1) * (t + m + 1) :=
      Nat.mul_le_mul_left _ (by omega)
    have h2 := Nat.div_le_div_right (c := 2) h1
    have h3 : 6 * ((t + m + 1) * (t + m + 1) / 2) ≤ 3 * ((t + m + 1) * (t + m + 1)) := by
      have := Nat.div_mul_le_self ((t + m + 1) * (t + m + 1)) 2
      omega
    omega
  omega

end G6Threshold
