import Mathlib

/-!
# T-7973: ECVRF / Chaum-Pedersen DLEQ Completeness, HVZK, Special Soundness & Batch Verification

Standalone Lean 4 + Mathlib formalization (zero `sorry`, standard axioms only) covering:
1. `dleq_completeness`: honest prover with `Y = d • G`, `Gamma = d • H`, `U = k • G`,
   `V = k • H`, `s = k + c * d` satisfies `s • G - c • Y = U` and `s • H - c • Gamma = V`.
2. `dleq_hvzk_simulator`: without knowing `d`, for any `(G, H, Y, Gamma)` and arbitrary
   chosen `(c, s)`, setting `U = s • G - c • Y` and `V = s • H - c • Gamma` satisfies
   `s • G = U + c • Y` and `s • H = V + c • Gamma`.
3. `dleq_special_soundness_group` & `dleq_special_soundness_extract_zmod`: two accepting
   transcripts `(U, V, c1, s1)` and `(U, V, c2, s2)` with `c1 ≠ c2` yield
   `(s1 - s2) • G = (c1 - c2) • Y`, `(s1 - s2) • H = (c1 - c2) • Gamma`, and in `ZMod r`
   (prime `r`) uniquely extract `d = (s1 - s2) * (c1 - c2)⁻¹` proving `d1 = d2`.
4. `dleq_false_statement_at_most_one_challenge`: on a false statement `Y = d • G`,
   `H = h • G`, `Gamma = (d' * h) • G` with `d' ≠ d` and `h ≠ 0` in `ZMod r`, no two
   distinct challenges `c1 ≠ c2` can both accept for the same commitment `(U, V)`.
5. `dleq_batch_completeness` & `dleq_batch_single_defect_nonzero`: arbitrary `Fin n`
   randomized batch verification completeness and strict non-zero rejection when a single
   proof carries an uncancelled defect.
-/

namespace ECVRFChaumPedersen

section GroupDLEQ

variable {G : Type*} [AddCommGroup G]

/-- **Chaum-Pedersen DLEQ completeness**: an honest prover knowing `d` with
`Y = d • G_gen`, `Gamma = d • H`, `U = k • G_gen`, `V = k • H`, and `s = k + c * d`
satisfies both verification equations `s • G_gen - c • Y = U` and `s • H - c • Gamma = V`. -/
theorem dleq_completeness (G_gen H : G) (d k c : ℤ) :
    let Y := d • G_gen
    let Gamma := d • H
    let U := k • G_gen
    let V := k • H
    let s := k + c * d
    s • G_gen - c • Y = U ∧ s • H - c • Gamma = V := by
  dsimp only
  constructor
  · rw [add_smul, smul_smul, add_sub_cancel_right]
  · rw [add_smul, smul_smul, add_sub_cancel_right]

/-- **Honest-Verifier Zero-Knowledge (HVZK) simulator**: without knowing any discrete log `d`,
for arbitrary `Y, Gamma : G` and arbitrary chosen challenge `c` and response `s`, the simulated
commitments `U = s • G_gen - c • Y` and `V = s • H - c • Gamma` satisfy the Chaum-Pedersen
verification equations identically. -/
theorem dleq_hvzk_simulator (G_gen H Y Gamma : G) (c s : ℤ) :
    let U := s • G_gen - c • Y
    let V := s • H - c • Gamma
    s • G_gen = U + c • Y ∧ s • H = V + c • Gamma := by
  dsimp only
  constructor <;> abel

/-- **2-forking special soundness (group level)**: two accepting transcripts
`(U, V, c1, s1)` and `(U, V, c2, s2)` for the same `(U, V)` satisfy
`(s1 - s2) • G_gen = (c1 - c2) • Y` and `(s1 - s2) • H = (c1 - c2) • Gamma`. -/
theorem dleq_special_soundness_group (G_gen H Y Gamma U V : G) (c1 s1 c2 s2 : ℤ)
    (h1g : s1 • G_gen = U + c1 • Y) (h2g : s2 • G_gen = U + c2 • Y)
    (h1h : s1 • H = V + c1 • Gamma) (h2h : s2 • H = V + c2 • Gamma) :
    (s1 - s2) • G_gen = (c1 - c2) • Y ∧ (s1 - s2) • H = (c1 - c2) • Gamma := by
  constructor
  · rw [sub_smul, sub_smul, h1g, h2g]
    abel
  · rw [sub_smul, sub_smul, h1h, h2h]
    abel

/-- **Randomized batch verification completeness**: for any `n` valid DLEQ transcripts
`s i • G_gen - c i • Y i = U i` and `s i • H i - c i • Gamma i = V i`, and any batch
weights `ρ, τ : Fin n → ℤ`, the single combined multi-scalar equation equals `0`. -/
theorem dleq_batch_completeness {n : ℕ} (G_gen : G)
    (H Y Gamma U V : Fin n → G) (c s ρ τ : Fin n → ℤ)
    (hg : ∀ i, s i • G_gen - c i • Y i = U i)
    (hh : ∀ i, s i • H i - c i • Gamma i = V i) :
    (∑ i : Fin n, ρ i * s i) • G_gen +
      (∑ i : Fin n, (τ i * s i) • H i) -
      (∑ i : Fin n, (ρ i * c i) • Y i) -
      (∑ i : Fin n, (τ i * c i) • Gamma i) -
      (∑ i : Fin n, ρ i • U i) -
      (∑ i : Fin n, τ i • V i) = 0 := by
  have hGpart : (∑ i : Fin n, ρ i * s i) • G_gen -
      (∑ i : Fin n, (ρ i * c i) • Y i) -
      (∑ i : Fin n, ρ i • U i) = 0 := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← hg i, smul_sub, smul_smul, smul_smul]
    abel
  have hHpart : (∑ i : Fin n, (τ i * s i) • H i) -
      (∑ i : Fin n, (τ i * c i) • Gamma i) -
      (∑ i : Fin n, τ i • V i) = 0 := by
    rw [← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_eq_zero
    intro i _
    rw [← hh i, smul_sub, smul_smul, smul_smul]
    abel
  have hrearr :
      (∑ i : Fin n, ρ i * s i) • G_gen +
        (∑ i : Fin n, (τ i * s i) • H i) -
        (∑ i : Fin n, (ρ i * c i) • Y i) -
        (∑ i : Fin n, (τ i * c i) • Gamma i) -
        (∑ i : Fin n, ρ i • U i) -
        (∑ i : Fin n, τ i • V i) =
      ((∑ i : Fin n, ρ i * s i) • G_gen -
        (∑ i : Fin n, (ρ i * c i) • Y i) -
        (∑ i : Fin n, ρ i • U i)) +
      ((∑ i : Fin n, (τ i * s i) • H i) -
        (∑ i : Fin n, (τ i * c i) • Gamma i) -
        (∑ i : Fin n, τ i • V i)) := by abel
  rw [hrearr, hGpart, hHpart, add_zero]

/-- **Single-defect batch rejection**: if every index `j ≠ i0` satisfies
`s j • G_gen - c j • Y j = U j`, while index `i0` carries a scalar defect
`s i0 • G_gen - c i0 • Y i0 - U i0 = δ • G_gen` where `G_gen` has exact order `r`
and `¬ r ∣ (ρ i0 * δ)`, then the batched `G`-check is strictly nonzero. -/
theorem dleq_batch_single_defect_nonzero {n : ℕ} (G_gen : G) (r : ℤ)
    (hord : ∀ m : ℤ, m • G_gen = 0 ↔ r ∣ m)
    (Y U : Fin n → G) (c s ρ : Fin n → ℤ)
    (i0 : Fin n) (δ : ℤ)
    (hgood : ∀ j : Fin n, j ≠ i0 → s j • G_gen - c j • Y j = U j)
    (hbad : s i0 • G_gen - c i0 • Y i0 - U i0 = δ • G_gen)
    (hndiv : ¬ r ∣ (ρ i0 * δ)) :
    (∑ i : Fin n, ρ i * s i) • G_gen -
      (∑ i : Fin n, (ρ i * c i) • Y i) -
      (∑ i : Fin n, ρ i • U i) ≠ 0 := by
  have hsum :
      (∑ i : Fin n, ρ i * s i) • G_gen -
        (∑ i : Fin n, (ρ i * c i) • Y i) -
        (∑ i : Fin n, ρ i • U i) =
      ∑ i : Fin n, ρ i • (s i • G_gen - c i • Y i - U i) := by
    rw [Finset.sum_smul, ← Finset.sum_sub_distrib, ← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro i _
    rw [smul_sub, smul_sub, smul_smul, smul_smul]
  rw [hsum]
  have hsingle :
      (∑ i : Fin n, ρ i • (s i • G_gen - c i • Y i - U i)) =
        ρ i0 • (s i0 • G_gen - c i0 • Y i0 - U i0) := by
    apply Finset.sum_eq_single i0
    · intro j _ hj
      rw [hgood j hj, sub_self, smul_zero]
    · intro hmem
      exact absurd (Finset.mem_univ i0) hmem
  rw [hsingle, hbad, smul_smul]
  intro hzero
  exact hndiv ((hord (ρ i0 * δ)).mp hzero)

end GroupDLEQ

section PrimeOrderSoundness

/-- **Special soundness witness extraction in `ZMod r`**: for prime `r`, if two accepting
transcripts share `(U, V)` with `c1 ≠ c2`, so `s1 - s2 = (c1 - c2) * dY` and
`s1 - s2 = (c1 - c2) * dG`, then `dY = dG = (s1 - s2) * (c1 - c2)⁻¹`. -/
theorem dleq_special_soundness_extract_zmod {r : ℕ} [Fact (Nat.Prime r)]
    (c1 s1 c2 s2 dY dG : ZMod r)
    (hc : c1 ≠ c2)
    (hY : s1 - s2 = (c1 - c2) * dY)
    (hG : s1 - s2 = (c1 - c2) * dG) :
    dY = dG ∧ dY = (s1 - s2) * (c1 - c2)⁻¹ := by
  have hne : c1 - c2 ≠ 0 := sub_ne_zero.mpr hc
  have hdY : dY = (s1 - s2) * (c1 - c2)⁻¹ := by
    rw [hY]
    field_simp [hne]
  have hdG : dG = (s1 - s2) * (c1 - c2)⁻¹ := by
    rw [hG]
    field_simp [hne]
  exact ⟨hdY.trans hdG.symm, hdY⟩

/-- **False-statement soundness (at most one accepting challenge)**: over prime `ZMod r`,
on a false DLEQ statement where `log_G(Y) = d`, `log_G(H) = h ≠ 0`, and
`log_G(Gamma) = d' * h` with `d' ≠ d`, two distinct challenges `c1 ≠ c2` cannot both
admit accepting responses `(s1, s2)` for the same commitments `(u, v)`. -/
theorem dleq_false_statement_at_most_one_challenge {r : ℕ} [Fact (Nat.Prime r)]
    (d d' h u v c1 s1 c2 s2 : ZMod r)
    (hh : h ≠ 0) (hne_d : d' ≠ d) (hc : c1 ≠ c2)
    (h1g : s1 = u + c1 * d) (h2g : s2 = u + c2 * d)
    (h1h : s1 * h = v + c1 * (d' * h)) (h2h : s2 * h = v + c2 * (d' * h)) :
    False := by
  have hdiff_g : s1 - s2 = (c1 - c2) * d := by linear_combination h1g - h2g
  have hdiff_h : (s1 - s2) * h = (c1 - c2) * (d' * h) := by linear_combination h1h - h2h
  rw [hdiff_g] at hdiff_h
  have hzero : (c1 - c2) * (d' - d) * h = 0 := by linear_combination -hdiff_h
  have hne1 : c1 - c2 ≠ 0 := sub_ne_zero.mpr hc
  have hne2 : d' - d ≠ 0 := sub_ne_zero.mpr hne_d
  exact mul_ne_zero (mul_ne_zero hne1 hne2) hh hzero

end PrimeOrderSoundness

end ECVRFChaumPedersen
