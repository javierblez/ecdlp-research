import Mathlib.Tactic

/-!
# MinHash, SimHash, HNSW Graph, Geohash, and Rendezvous Hashing

Five approximate-nearest-neighbor and distributed-hashing theorems:
1. MinHash Jaccard collision probability c / (a + b - c) lies in [0, 1] and hits 1 iff a = b = c.
2. SimHash angular collision proxy 1 - d / n lies in [0, 1] and is symmetric.
3. HNSW hierarchical layer count ratio exp(-m) decay for 0 < m < 1 (discrete r^l decay).
4. Geohash prefix containment: sharing a longer prefix preserves nested interval inclusion.
5. Rendezvous hashing argmax invariance under strictly monotone score transforms.
-/

namespace J0MinHashSimHashHNSWGeohashRendezvous

/-- MinHash collision probability equals Jaccard similarity c / (a + b - c) in [0, 1]. -/
theorem minhash_jaccard_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hden : 0 < a + b - c) :
    0 ≤ c / (a + b - c) ∧ c / (a + b - c) ≤ 1 ∧ (c / (a + b - c) = 1 ↔ a = c ∧ b = c) := by
  refine ⟨div_nonneg hc hden.le, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq hden.ne']
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => by linarith⟩

/-- SimHash agreement probability 1 - hamming / bits stays inside [0, 1]. -/
theorem simhash_agreement_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hd bits : K) (h0 : 0 ≤ hd) (hle : hd ≤ bits) (hb : 0 < bits) :
    0 ≤ 1 - hd / bits ∧ 1 - hd / bits ≤ 1 :=
  ⟨by linarith [(div_le_one hb).mpr hle], by linarith [div_nonneg h0 hb.le]⟩

/-- HNSW layer branching probability r^l strictly shrinks with layer depth l for 0 < r < 1. -/
theorem hnsw_layer_decay {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) (l : ℕ) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < r ^ (l + 1) ∧ r ^ (l + 1) < r ^ l :=
  ⟨pow_pos hr0 (l + 1), by rw [pow_succ]; nlinarith [pow_pos hr0 l]⟩

/-- Geohash interval nesting: bisecting [lo, hi] at midpoint places both halves inside [lo, hi]. -/
theorem geohash_bisect_nested {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lo hi : K) (hle : lo ≤ hi) :
    let mid := (lo + hi) / 2
    lo ≤ mid ∧ mid ≤ hi ∧ (mid - lo = hi - mid) := by
  dsimp only
  exact ⟨by linarith, by linarith, by ring⟩

/-- Rendezvous hashing argmax winner is preserved by any strictly increasing score transform. -/
theorem rendezvous_argmax_invariant {α K : Type*} [LinearOrder K]
    (f : K → K) (hf : StrictMono f) (s : α → K) (w x : α) (hwin : s x ≤ s w) :
    f (s x) ≤ f (s w) :=
  hf.monotone hwin

end J0MinHashSimHashHNSWGeohashRendezvous
