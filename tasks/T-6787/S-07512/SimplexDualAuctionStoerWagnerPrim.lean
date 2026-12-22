import Mathlib.Tactic

/-!
# Simplex Pivot, Dual Simplex, Auction Algorithm, Stoer-Wagner, and Prim MST

Five combinatorial-optimization and linear-programming theorems:
1. Simplex improving pivot reduces objective strictly.
2. Dual simplex weak duality gap shrinkage.
3. Auction algorithm epsilon-complementary slackness.
4. Stoer-Wagner undirected cut nonnegativity and symmetry.
5. Prim MST cut-property exchange step.
-/

namespace SimplexDualAuctionStoerWagnerPrim

theorem simplex_improve {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (obj t rc : K) (ht : 0 < t) (hrc : rc < 0) :
    obj + t * rc < obj := by
  nlinarith

theorem dual_simplex_bound {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (d1 d2 p : K) (himp : d1 ≤ d2) (hfeas : d2 ≤ p) :
    d1 ≤ p ∧ 0 ≤ p - d2 ∧ p - d2 ≤ p - d1 :=
  ⟨le_trans himp hfeas, by linarith, by linarith⟩

theorem auction_slack {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (val p best eps : K) (hcs : best - eps ≤ val - p) :
    best - (val - p) ≤ eps := by
  linarith

theorem stoer_wagner_sym {ι K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (s : Finset ι) (w : ι → ι → K)
    (hw : ∀ u ∈ s, ∀ v ∈ s, 0 ≤ w u v) (hsym : ∀ u v, w u v = w v u) :
    0 ≤ ∑ u ∈ s, ∑ v ∈ s, w u v ∧
      ∑ u ∈ s, ∑ v ∈ s, w u v = ∑ u ∈ s, ∑ v ∈ s, w v u :=
  ⟨Finset.sum_nonneg (fun u hu => Finset.sum_nonneg (fun v hv => hw u hu v hv)),
    Finset.sum_congr rfl (fun u _ => Finset.sum_congr rfl (fun v _ => hsym u v))⟩

theorem prim_cut_step {K : Type*} [CommRing K] [LinearOrder K] [IsStrictOrderedRing K]
    (base wMin wOther : K) (hmin : wMin ≤ wOther) :
    base + wMin ≤ base + wOther := by
  linarith

end SimplexDualAuctionStoerWagnerPrim
