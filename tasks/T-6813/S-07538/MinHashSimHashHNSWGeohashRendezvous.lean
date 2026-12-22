import Mathlib.Tactic

/-!
# MinHash, SimHash, HNSW Graph, Geohash, and Rendezvous Hashing

Five approximate-nearest-neighbor and distributed-hashing theorems:
1. MinHash Jaccard similarity bounds and unit iff.
2. SimHash agreement probability bounds.
3. HNSW layer branching probability strict decay.
4. Geohash bisection nesting and equal-half symmetry.
5. Rendezvous hashing argmax invariance under strict monotone maps.
-/

namespace MinHashSimHashHNSWGeohashRendezvous

theorem minhash_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (a b c : K) (hc : 0 ≤ c) (hca : c ≤ a) (hcb : c ≤ b) (hden : 0 < a + b - c) :
    0 ≤ c / (a + b - c) ∧ c / (a + b - c) ≤ 1 ∧ (c / (a + b - c) = 1 ↔ a = c ∧ b = c) := by
  refine ⟨div_nonneg hc hden.le, (div_le_one hden).mpr (by linarith), ?_⟩
  rw [div_eq_one_iff_eq hden.ne']
  exact ⟨fun h => ⟨by linarith, by linarith⟩, fun ⟨h1, h2⟩ => by linarith⟩

theorem simhash_bounds {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (hd bits : K) (h0 : 0 ≤ hd) (hle : hd ≤ bits) (hb : 0 < bits) :
    0 ≤ 1 - hd / bits ∧ 1 - hd / bits ≤ 1 :=
  ⟨by linarith [(div_le_one hb).mpr hle], by linarith [div_nonneg h0 hb.le]⟩

theorem hnsw_decay {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (r : K) (l : ℕ) (hr0 : 0 < r) (hr1 : r < 1) :
    0 < r ^ (l + 1) ∧ r ^ (l + 1) < r ^ l :=
  ⟨pow_pos hr0 (l + 1), by rw [pow_succ]; nlinarith [pow_pos hr0 l]⟩

theorem geohash_nested {K : Type*} [Field K] [LinearOrder K] [IsStrictOrderedRing K]
    (lo hi : K) (hle : lo ≤ hi) :
    let mid := (lo + hi) / 2
    lo ≤ mid ∧ mid ≤ hi ∧ (mid - lo = hi - mid) := by
  dsimp only; exact ⟨by linarith, by linarith, by ring⟩

theorem rendezvous_invariant {α K : Type*} [LinearOrder K]
    (f : K → K) (hf : StrictMono f) (s : α → K) (w x : α) (hwin : s x ≤ s w) :
    f (s x) ≤ f (s w) :=
  hf.monotone hwin

end MinHashSimHashHNSWGeohashRendezvous
