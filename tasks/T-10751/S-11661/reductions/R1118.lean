import Mathlib

namespace ECDLP.R1118

private lemma sq_le_sq_of_le {a b : Nat} (h : a <= b) : a ^ 2 <= b ^ 2 := by
  have hh : a * a <= b * b := Nat.mul_le_mul h h
  simpa [pow_two] using hh

/-- Kuhn-Struik all-M-target total-work and storage conservation.

Variables:
- `M` is the number of independent targets (with `M >= 1`).
- `r` is the prime subgroup order.
- `Wall` is the aggregate all-targets collision search work.
- `S` is target-table storage.
- `Wtot` is total work including storage.
- `Wavg` is amortized per-target work.

Hypotheses:
- `M * r <= Wall ^ 2`   (aggregate collision floor)
- `M <= S`              (target-table storage floor)
- `Wall + S <= Wtot`    (total-work accounting)
- `Wall <= M * Wavg`    (amortization relation)

Conclusions:
- (a) `r <= Wall ^ 2`
- (b) `M * r + M ^ 2 <= Wtot ^ 2`
- (c) `r + 1 <= Wtot ^ 2`
- (d) `r <= M * Wavg ^ 2`
-/
theorem H2 (M r S Wall Wtot Wavg : Nat)
    (hM : 1 <= M)
    (hfloor : M * r <= Wall ^ 2)
    (hS : M <= S)
    (htot : Wall + S <= Wtot)
    (havg : Wall <= M * Wavg) :
    (r <= Wall ^ 2) ∧
    (M * r + M ^ 2 <= Wtot ^ 2) ∧
    (r + 1 <= Wtot ^ 2) ∧
    (r <= M * Wavg ^ 2) := by
  -- (a) Since M >= 1, r <= M * r <= Wall^2.
  have hMr : r <= M * r := by
    calc r = 1 * r := by ring
      _ <= M * r := Nat.mul_le_mul_right r hM
  have ha : r <= Wall ^ 2 := le_trans hMr hfloor
  -- Storage square floor: M^2 <= S^2.
  have hSS : M ^ 2 <= S ^ 2 := sq_le_sq_of_le hS
  -- Expand the square of the total-work lower bound.
  have hsq : (Wall + S) ^ 2 = Wall ^ 2 + 2 * Wall * S + S ^ 2 := by ring
  have hsum : Wall ^ 2 + M ^ 2 <= (Wall + S) ^ 2 := by
    rw [hsq]
    have h1 : Wall ^ 2 + M ^ 2 <= Wall ^ 2 + S ^ 2 :=
      Nat.add_le_add_left hSS (Wall ^ 2)
    have h2 : Wall ^ 2 + S ^ 2 <= Wall ^ 2 + 2 * Wall * S + S ^ 2 := by
      have hnonneg : S ^ 2 <= 2 * Wall * S + S ^ 2 :=
        Nat.le_add_left (S ^ 2) (2 * Wall * S)
      simpa [Nat.add_assoc] using Nat.add_le_add_left hnonneg (Wall ^ 2)
    exact le_trans h1 h2
  have hfloor_sum : M * r + M ^ 2 <= (Wall + S) ^ 2 :=
    le_trans (Nat.add_le_add_right hfloor (M ^ 2)) hsum
  have htot_sq : (Wall + S) ^ 2 <= Wtot ^ 2 :=
    sq_le_sq_of_le htot
  have hb : M * r + M ^ 2 <= Wtot ^ 2 := le_trans hfloor_sum htot_sq
  -- (c) M*r + M^2 >= r + 1 because M*r >= r and M^2 >= 1.
  have hM2 : 1 <= M ^ 2 := by
    calc 1 = 1 * 1 := by ring
      _ <= M * M := Nat.mul_le_mul hM hM
      _ = M ^ 2 := by ring
  have hc0 : r + 1 <= M * r + M ^ 2 := Nat.add_le_add hMr hM2
  have hc : r + 1 <= Wtot ^ 2 := le_trans hc0 hb
  -- (d) Square the amortization relation and cancel the positive factor M.
  have havg_sq : Wall ^ 2 <= (M * Wavg) ^ 2 :=
    sq_le_sq_of_le havg
  have hchain : M * r <= (M * Wavg) ^ 2 := le_trans hfloor havg_sq
  have hrewrite : (M * Wavg) ^ 2 = M * (M * Wavg ^ 2) := by ring
  have hchain' : M * r <= M * (M * Wavg ^ 2) := by
    rw [hrewrite] at hchain
    exact hchain
  have hd : r <= M * Wavg ^ 2 :=
    Nat.le_of_mul_le_mul_left hchain' (Nat.lt_of_lt_of_le Nat.zero_lt_one hM)
  exact ⟨ha, hb, hc, hd⟩

/-- Alias with an explicit conjunction name matching the reduction statement. -/
theorem H2_all (M r S Wall Wtot Wavg : Nat)
    (hM : 1 <= M)
    (hfloor : M * r <= Wall ^ 2)
    (hS : M <= S)
    (htot : Wall + S <= Wtot)
    (havg : Wall <= M * Wavg) :
    (r <= Wall ^ 2) ∧
    (M * r + M ^ 2 <= Wtot ^ 2) ∧
    (r + 1 <= Wtot ^ 2) ∧
    (r <= M * Wavg ^ 2) :=
  H2 M r S Wall Wtot Wavg hM hfloor hS htot havg

/-- Specialization to the single-target case M = 1. -/
theorem H2_single (r S Wall Wtot Wavg : Nat)
    (hfloor : r <= Wall ^ 2)
    (hS : 1 <= S)
    (htot : Wall + S <= Wtot)
    (havg : Wall <= Wavg) :
    (r <= Wall ^ 2) ∧
    (r + 1 <= Wtot ^ 2) ∧
    (r <= Wavg ^ 2) := by
  have h := H2 1 r S Wall Wtot Wavg (le_refl 1) (by simpa using hfloor) hS htot
    (by simpa using havg)
  refine ⟨h.1, h.2.2.1, ?_⟩
  simpa using h.2.2.2

end ECDLP.R1118
