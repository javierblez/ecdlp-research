import Mathlib
import Mathlib.Tactic.Ring

/-!
# ECDLP.R1119 — Multi-query amortization collapse

Step 3 (`ECDLP.R1119.H3`) formalizes the arithmetic collapse for curve-specific
preprocessing amortized across `Q >= 1` independent targets on a prime-order
subgroup of order `r` in a general prime-field elliptic curve `E / F_p`.

Model variables:
* `S` is the stored advice size;
* `T` is the per-target online query work;
* `r` is the prime subgroup order;
* `Wpre` is the one-time curve-specific preprocessing work, with `Wpre >= S`;
* `Q` is the number of independent targets (`Q >= 1`);
* `Wall = Wpre + Q * T` is the total amortized work;
* `Wavg` is the per-target amortized work, with `Q * Wavg >= Wall`.

Under the Corrigan-Gibbs--Kogan non-uniform bound `(S + 1) * T^2 >= r` and
`S >= 1`, the theorem proves the total-work collapse
`8 * Wall^3 >= 27 * Q^2 * r`, the per-target collapse
`8 * Q * Wavg^3 >= 27 * r`, the single-target specialization
`Q = 1 -> 8 * Wavg^3 >= 27 * r`, and the preprocessing-dominated
specialization `Q = 1 -> Wpre >= r -> Wavg >= r`.

All proofs use only natural-number arithmetic and standard axioms, with no
`sorry`.
-/

namespace ECDLP.R1119

/-- Exact cubic AM-GM inequality with the nonnegative factor identity
`4 (S + T)^3 - 27 S T^2 = (T - 2S)^2 (4T + S)`. -/
theorem cubic_amgm (S T : ℕ) : 4 * (S + T) ^ 3 ≥ 27 * S * T ^ 2 := by
  have hid : (4 : ℤ) * ((S + T : ℕ) : ℤ) ^ 3
      = 27 * (S : ℤ) * (T : ℤ) ^ 2
        + ((T : ℤ) - 2 * (S : ℤ)) ^ 2 * (4 * (T : ℤ) + (S : ℤ)) := by
    push_cast
    ring
  have hnonneg : (0 : ℤ) ≤
      ((T : ℤ) - 2 * (S : ℤ)) ^ 2 * (4 * (T : ℤ) + (S : ℤ)) := by
    apply mul_nonneg (sq_nonneg _)
    positivity
  have hcast : (27 * S * T ^ 2 : ℤ) ≤ 4 * ((S + T : ℕ) : ℤ) ^ 3 := by
    rw [hid]
    linarith
  exact_mod_cast hcast

/-- R1119 Step 3: multi-query amortization collapse.

For `S >= 1`, `Q >= 1`, `Wpre >= S`, `(S + 1) * T^2 >= r`,
`Wall >= Wpre + Q * T`, and `Q * Wavg >= Wall`:

1. `8 * Wall^3 >= 27 * Q^2 * r`;
2. `8 * Q * Wavg^3 >= 27 * r`;
3. at `Q = 1`, `8 * Wavg^3 >= 27 * r`;
4. at `Q = 1` with preprocessing `Wpre >= r`, `Wavg >= r`. -/
theorem H3
    (S T r Wpre Q Wall Wavg : ℕ)
    (hS : 1 ≤ S)
    (hQ : 1 ≤ Q)
    (hpre : S ≤ Wpre)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hWall : Wpre + Q * T ≤ Wall)
    (havg : Wall ≤ Q * Wavg) :
    (8 * Wall ^ 3 ≥ 27 * Q ^ 2 * r) ∧
      (8 * Q * Wavg ^ 3 ≥ 27 * r) ∧
      (Q = 1 → 8 * Wavg ^ 3 ≥ 27 * r) ∧
      (Q = 1 → Wpre ≥ r → Wavg ≥ r) := by
  -- Step A: `S + Q*T <= Wpre + Q*T <= Wall`.
  have hST : S + Q * T ≤ Wall := by
    calc
      S + Q * T ≤ Wpre + Q * T :=
        Nat.add_le_add_right hpre (Q * T)
      _ ≤ Wall := hWall
  have hcubeWall : (S + Q * T) ^ 3 ≤ Wall ^ 3 :=
    Nat.pow_le_pow_left hST 3
  -- Step B: cubic AM-GM `4 (S + Q*T)^3 >= 27 S (Q*T)^2`.
  have hamgm : 4 * (S + Q * T) ^ 3 ≥ 27 * S * (Q * T) ^ 2 :=
    cubic_amgm S (Q * T)
  -- Step C: `S >= 1` makes `S + 1 <= 2*S`, hence `r <= 2*S*T^2`.
  have hSp1 : S + 1 ≤ 2 * S := by omega
  have hCGK' : r ≤ (S + 1) * T ^ 2 := hCGK
  have htwoST : (S + 1) * T ^ 2 ≤ 2 * S * T ^ 2 := by
    calc
      (S + 1) * T ^ 2 ≤ (2 * S) * T ^ 2 :=
        Nat.mul_le_mul_right (T ^ 2) hSp1
      _ = 2 * S * T ^ 2 := by ring
  have hr2ST : r ≤ 2 * S * T ^ 2 := le_trans hCGK' htwoST
  -- Step D: scale AM-GM by 2 and combine with `r <= 2*S*T^2`.
  have hA : 8 * (S + Q * T) ^ 3 ≥ 54 * S * (Q * T) ^ 2 := by
    calc
      8 * (S + Q * T) ^ 3 = 2 * (4 * (S + Q * T) ^ 3) := by ring
      _ ≥ 2 * (27 * S * (Q * T) ^ 2) := Nat.mul_le_mul_left 2 hamgm
      _ = 54 * S * (Q * T) ^ 2 := by ring
  have hB : 54 * S * (Q * T) ^ 2 ≥ 27 * Q ^ 2 * r := by
    have hq : S * (Q * T) ^ 2 = Q ^ 2 * (S * T ^ 2) := by ring
    have hrscale : 27 * r ≤ 54 * S * T ^ 2 := by
      calc
        27 * r ≤ 27 * (2 * S * T ^ 2) := Nat.mul_le_mul_left 27 hr2ST
        _ = 54 * S * T ^ 2 := by ring
    calc
      54 * S * (Q * T) ^ 2 = Q ^ 2 * (54 * S * T ^ 2) := by ring
      _ ≥ Q ^ 2 * (27 * r) := Nat.mul_le_mul_left (Q ^ 2) hrscale
      _ = 27 * Q ^ 2 * r := by ring
  have hwall3 : 8 * Wall ^ 3 ≥ 27 * Q ^ 2 * r := by
    calc
      8 * Wall ^ 3 ≥ 8 * (S + Q * T) ^ 3 :=
        Nat.mul_le_mul_left 8 hcubeWall
      _ ≥ 54 * S * (Q * T) ^ 2 := hA
      _ ≥ 27 * Q ^ 2 * r := hB
  -- Step E: `Wall <= Q*Wavg` gives `8 Q^3 Wavg^3 >= 8 Wall^3`, then
  -- cancel `Q^2 >= 1` to obtain the per-target collapse.
  have hcubeAvg : Wall ^ 3 ≤ (Q * Wavg) ^ 3 :=
    Nat.pow_le_pow_left havg 3
  have hQ3 : 8 * (Q * Wavg) ^ 3 ≥ 8 * Wall ^ 3 :=
    Nat.mul_le_mul_left 8 hcubeAvg
  have hraw : 8 * Q ^ 3 * Wavg ^ 3 ≥ 27 * Q ^ 2 * r := by
    calc
      8 * Q ^ 3 * Wavg ^ 3 = 8 * (Q * Wavg) ^ 3 := by ring
      _ ≥ 8 * Wall ^ 3 := hQ3
      _ ≥ 27 * Q ^ 2 * r := hwall3
  have hQ2pos : 0 < Q ^ 2 := by positivity
  have hfactored : Q ^ 2 * (8 * Q * Wavg ^ 3) ≥ Q ^ 2 * (27 * r) := by
    calc
      Q ^ 2 * (8 * Q * Wavg ^ 3) = 8 * Q ^ 3 * Wavg ^ 3 := by ring
      _ ≥ 27 * Q ^ 2 * r := hraw
      _ = Q ^ 2 * (27 * r) := by ring
  have havg3 : 8 * Q * Wavg ^ 3 ≥ 27 * r :=
    Nat.le_of_mul_le_mul_left hfactored hQ2pos
  -- Step F: single-target collapse and preprocessing-dominated consequence.
  have hQ1 : Q = 1 → 8 * Wavg ^ 3 ≥ 27 * r := by
    intro h1
    subst Q
    simpa using havg3
  have hQ1avg : Q = 1 → Wpre ≥ r → Wavg ≥ r := by
    intro h1 hWpre
    subst Q
    have hWpreLe : Wpre ≤ Wall := by
      have hW : Wpre + 1 * T ≤ Wall := by simpa using hWall
      have hle : Wpre ≤ Wpre + 1 * T := Nat.le_add_right Wpre (1 * T)
      exact le_trans hle hW
    have hWallLe : Wall ≤ Wavg := by simpa using havg
    exact le_trans hWpre (le_trans hWpreLe hWallLe)
  exact ⟨hwall3, havg3, hQ1, hQ1avg⟩

/-- Main theorem of reduction wave R1119, Step 3: multi-query amortization
collapse for general prime-field elliptic curves. -/
theorem main
    (S T r Wpre Q Wall Wavg : ℕ)
    (hS : 1 ≤ S)
    (hQ : 1 ≤ Q)
    (hpre : S ≤ Wpre)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hWall : Wpre + Q * T ≤ Wall)
    (havg : Wall ≤ Q * Wavg) :
    (8 * Wall ^ 3 ≥ 27 * Q ^ 2 * r) ∧
      (8 * Q * Wavg ^ 3 ≥ 27 * r) ∧
      (Q = 1 → 8 * Wavg ^ 3 ≥ 27 * r) ∧
      (Q = 1 → Wpre ≥ r → Wavg ≥ r) :=
  H3 S T r Wpre Q Wall Wavg hS hQ hpre hCGK hWall havg

end ECDLP.R1119

-- Endpoint abbreviations matching task names `ECDLP.R1119.H3` and
-- `ECDLP.R1119.main`.
theorem ECDLP_R1119_H3
    (S T r Wpre Q Wall Wavg : ℕ)
    (hS : 1 ≤ S)
    (hQ : 1 ≤ Q)
    (hpre : S ≤ Wpre)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hWall : Wpre + Q * T ≤ Wall)
    (havg : Wall ≤ Q * Wavg) :
    (8 * Wall ^ 3 ≥ 27 * Q ^ 2 * r) ∧
      (8 * Q * Wavg ^ 3 ≥ 27 * r) ∧
      (Q = 1 → 8 * Wavg ^ 3 ≥ 27 * r) ∧
      (Q = 1 → Wpre ≥ r → Wavg ≥ r) :=
  ECDLP.R1119.H3 S T r Wpre Q Wall Wavg hS hQ hpre hCGK hWall havg

theorem ECDLP_R1119_main
    (S T r Wpre Q Wall Wavg : ℕ)
    (hS : 1 ≤ S)
    (hQ : 1 ≤ Q)
    (hpre : S ≤ Wpre)
    (hCGK : (S + 1) * T ^ 2 ≥ r)
    (hWall : Wpre + Q * T ≤ Wall)
    (havg : Wall ≤ Q * Wavg) :
    (8 * Wall ^ 3 ≥ 27 * Q ^ 2 * r) ∧
      (8 * Q * Wavg ^ 3 ≥ 27 * r) ∧
      (Q = 1 → 8 * Wavg ^ 3 ≥ 27 * r) ∧
      (Q = 1 → Wpre ≥ r → Wavg ≥ r) :=
  ECDLP.R1119.main S T r Wpre Q Wall Wavg hS hQ hpre hCGK hWall havg
