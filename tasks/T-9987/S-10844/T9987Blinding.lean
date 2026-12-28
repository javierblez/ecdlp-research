import Mathlib.Tactic

/-!
# T-9987 (Wave R1091 Step 1): Blinding Bijection & Zero-Slack Worst-Case = Average-Case Theorem

Standalone Lean 4 formalization in `ECDLP.R1091.Blinding` (zero `sorry`, zero warnings,
standard axioms only):
1. Both right translation `x ↦ x + s` and left translation `s ↦ n + s` are bijective on `ZMod r`.
2. Zero-slack cardinality (both `Finset` and `Set`) and exact worst-case = average-case
   rational success fraction `|{s : n + s ∈ S}| / r = |S| / r`, target-independence across
   all `n₁, n₂ : ZMod r`, and exact `k`-fold independent failure count `(r - |S|)^k`.
3. Injectivity of `k : Fin r ↦ k • P` and `k : ZMod r ↦ k.val • P` for any `P` of exact
   order `r`, plus exact group-level blinding transport `n.val • P + s.val • P = (n + s).val • P`.
-/

namespace ECDLP.R1091.Blinding

/-- Theorem 1: Right blinding translation `x ↦ x + s` is bijective on `ZMod r`. -/
theorem blinding_right_bijective (r : ℕ) (s : ZMod r) :
    Function.Bijective (fun x : ZMod r => x + s) := by
  refine ⟨fun a b h => add_right_cancel h, fun y => ⟨y - s, sub_add_cancel y s⟩⟩

/-- Theorem 2: Left blinding translation `s ↦ n + s` is bijective on `ZMod r`. -/
theorem blinding_left_bijective (r : ℕ) (n : ZMod r) :
    Function.Bijective (fun s : ZMod r => n + s) := by
  refine ⟨fun a b h => add_left_cancel h, fun y => ⟨y - n, add_sub_cancel n y⟩⟩

/-- Explicit equivalence `ZMod r ≃ ZMod r` given by `s ↦ n + s`. -/
def blindingEquiv (r : ℕ) (n : ZMod r) : ZMod r ≃ ZMod r where
  toFun := fun s => n + s
  invFun := fun y => y - n
  left_inv := fun s => add_sub_cancel_left n s
  right_inv := fun y => add_sub_cancel n y

/-- Theorem 3: Exact zero-slack `Finset` cardinality: for any fixed `n : ZMod r` and
solvable subset `S : Finset (ZMod r)`, the number of blinding shifts `s` with `n + s ∈ S`
is identically `S.card`. -/
theorem zero_slack_finset_card (r : ℕ) [NeZero r] (n : ZMod r) (S : Finset (ZMod r)) :
    (Finset.univ.filter (fun s : ZMod r => n + s ∈ S)).card = S.card := by
  refine Finset.card_bij (fun s _ => n + s) ?_ ?_ ?_
  · intro s hs
    exact (Finset.mem_filter.mp hs).2
  · intro a _ b _ h
    exact add_left_cancel h
  · intro y hy
    refine ⟨y - n, Finset.mem_filter.mpr ⟨Finset.mem_univ _, ?_⟩, add_sub_cancel n y⟩
    rw [add_sub_cancel]
    exact hy

/-- Theorem 4: Exact zero-slack `Set` cardinality via `Nat.card`. -/
theorem zero_slack_set_card (r : ℕ) (n : ZMod r) (S : Set (ZMod r)) :
    Nat.card {s : ZMod r | n + s ∈ S} = Nat.card S := by
  let e : {s : ZMod r // n + s ∈ S} ≃ {y : ZMod r // y ∈ S} :=
    { toFun := fun s => ⟨n + s.1, s.2⟩
      invFun := fun y => ⟨y.1 - n, by rw [add_sub_cancel]; exact y.2⟩
      left_inv := fun s => Subtype.ext (add_sub_cancel_left n s.1)
      right_inv := fun y => Subtype.ext (add_sub_cancel n y.1) }
  exact Nat.card_congr e

/-- Theorem 5: Exact worst-case = average-case rational success fraction:
for every fixed target `n : ZMod r` and solvable set `S`, the blinding success probability
equals `|S| / r` with zero slack. -/
theorem zero_slack_success_fraction (r : ℕ) [NeZero r] (n : ZMod r) (S : Finset (ZMod r)) :
    ((Finset.univ.filter (fun s : ZMod r => n + s ∈ S)).card : ℚ) / (Fintype.card (ZMod r) : ℚ) =
      (S.card : ℚ) / (r : ℚ) := by
  rw [zero_slack_finset_card, ZMod.card]

/-- Theorem 6: Target-independence: any two targets `n₁, n₂ : ZMod r` have the exact same
number of successful blinding shifts into `S`. -/
theorem zero_slack_target_independent (r : ℕ) [NeZero r] (n₁ n₂ : ZMod r) (S : Finset (ZMod r)) :
    (Finset.univ.filter (fun s : ZMod r => n₁ + s ∈ S)).card =
      (Finset.univ.filter (fun s : ZMod r => n₂ + s ∈ S)).card := by
  rw [zero_slack_finset_card, zero_slack_finset_card]

/-- Theorem 7: Exact zero-slack complement count: the number of blinding shifts missing `S`
is identically `r - S.card`. -/
theorem zero_slack_miss_card (r : ℕ) [NeZero r] (n : ZMod r) (S : Finset (ZMod r)) :
    (Finset.univ.filter (fun s : ZMod r => n + s ∉ S)).card = r - S.card := by
  have hsum :
      (Finset.univ.filter (fun s : ZMod r => n + s ∈ S)).card +
      (Finset.univ.filter (fun s : ZMod r => n + s ∉ S)).card =
      (Finset.univ : Finset (ZMod r)).card := by
    rw [← Finset.card_union_of_disjoint
      (Finset.disjoint_filter.mpr (fun _ _ h1 h2 => h2 h1))]
    congr 1
    ext s
    simp [em]
  rw [zero_slack_finset_card, Finset.card_univ, ZMod.card] at hsum
  omega

/-- Theorem 8: Exact `k`-fold independent blinding failure count: for any fixed target `n`
and solvable subset `S`, the number of `k`-tuples `(s₁, …, sₖ) ∈ (ZMod r)^k` for which all
`k` blinded instances miss `S` is identically `(r - S.card)^k`. -/
theorem kfold_blinding_failure_card (r k : ℕ) [NeZero r] (n : ZMod r) (S : Finset (ZMod r)) :
    (Finset.univ.filter (fun v : Fin k → ZMod r => ∀ i : Fin k, n + v i ∉ S)).card =
      (r - S.card) ^ k := by
  have heq :
      Finset.univ.filter (fun v : Fin k → ZMod r => ∀ i : Fin k, n + v i ∉ S) =
      Fintype.piFinset (fun _ : Fin k => Finset.univ.filter (fun s : ZMod r => n + s ∉ S)) := by
    ext v
    simp [Fintype.mem_piFinset]
  rw [heq, Fintype.card_piFinset, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
    zero_slack_miss_card]

/-- Lemma 9: If `i ≤ j` and `i • P = j • P` in an additive group, then `(j - i) • P = 0`. -/
lemma nsmul_sub_eq_zero {G : Type} [AddGroup G] (P : G) {i j : ℕ}
    (hij : i • P = j • P) (hle : i ≤ j) : (j - i) • P = 0 := by
  have h1 : i • P + (j - i) • P = i • P + 0 := by
    rw [← add_nsmul, Nat.add_sub_of_le hle, ← hij, add_zero]
  exact add_left_cancel h1

/-- Theorem 10: The first `r` multiples `0 • P, 1 • P, …, (r - 1) • P` of a point `P` of exact
order `r` are pairwise distinct. -/
theorem first_r_multiples_injective {G : Type} [AddGroup G] (P : G) {r : ℕ}
    (hord : addOrderOf P = r) :
    Function.Injective (fun k : Fin r => (k : ℕ) • P) := by
  intro i j hij
  rcases le_total i.val j.val with hle | hle
  · have hsub : (j.val - i.val) • P = 0 := nsmul_sub_eq_zero P hij hle
    have hdvd0 : addOrderOf P ∣ j.val - i.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
    have hdvd : r ∣ j.val - i.val := by
      rw [hord] at hdvd0
      exact hdvd0
    have hz : j.val - i.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)
  · have hsub : (i.val - j.val) • P = 0 := nsmul_sub_eq_zero P hij.symm hle
    have hdvd0 : addOrderOf P ∣ i.val - j.val := addOrderOf_dvd_of_nsmul_eq_zero hsub
    have hdvd : r ∣ i.val - j.val := by
      rw [hord] at hdvd0
      exact hdvd0
    have hz : i.val - j.val = 0 := Nat.eq_zero_of_dvd_of_lt hdvd (by omega)
    exact Fin.ext (by omega)

/-- Theorem 11: Canonical indexing of the cyclic subgroup `⟨P⟩` by `ZMod r`:
`k : ZMod r ↦ k.val • P` is injective whenever `addOrderOf P = r`. -/
theorem zmod_smul_injective {G : Type} [AddGroup G] (P : G) {r : ℕ} [NeZero r]
    (hord : addOrderOf P = r) :
    Function.Injective (fun k : ZMod r => k.val • P) := by
  intro a b hab
  have hfin : (⟨a.val, ZMod.val_lt a⟩ : Fin r) = ⟨b.val, ZMod.val_lt b⟩ :=
    first_r_multiples_injective P hord hab
  have hval : a.val = b.val := congrArg Fin.val hfin
  exact (ZMod.val_injective r) hval

/-- Theorem 12: Exact group-level blinding transport: for `addOrderOf P = r`,
blinding `Q = n.val • P` by adding `s.val • P` produces `((n + s).val) • P`. -/
theorem blinding_group_transport {G : Type} [AddGroup G] (P : G) {r : ℕ} [NeZero r]
    (hord : addOrderOf P = r) (n s : ZMod r) :
    n.val • P + s.val • P = (n + s).val • P := by
  rw [← add_nsmul, ZMod.val_add]
  have hdiv : (n.val + s.val) % r + r * ((n.val + s.val) / r) = n.val + s.val :=
    Nat.mod_add_div (n.val + s.val) r
  have hrP : r • P = 0 := by
    rw [← hord]
    exact addOrderOf_nsmul_eq_zero P
  calc
    (n.val + s.val) • P = ((n.val + s.val) % r + r * ((n.val + s.val) / r)) • P := by
      rw [hdiv]
    _ = ((n.val + s.val) % r) • P + (r * ((n.val + s.val) / r)) • P := by
      rw [add_nsmul]
    _ = ((n.val + s.val) % r) • P + ((n.val + s.val) / r) • (r • P) := by
      rw [mul_nsmul]
    _ = ((n.val + s.val) % r) • P := by
      rw [hrP, smul_zero, add_zero]

end ECDLP.R1091.Blinding
