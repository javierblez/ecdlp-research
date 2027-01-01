import Mathlib
import Mathlib.Tactic.Ring

/-!
# ECDLP.R1123.H2 — Central-server DP storage and bandwidth conservation

Formal arithmetic core of the van Oorschot--Wiener parallel collision search
(PCS) distinguished-point model for the elliptic-curve discrete logarithm
problem on a prime-order subgroup of order `r` of a general prime-field curve
`E / F_p : y^2 = x^3 + a x + b` (`p > 3`, `4 a^3 + 27 b^2 != 0 (mod p)`).

Model quantities (all natural numbers):
* `r`      — prime order of the subgroup `<P>` (the search space size);
* `M`      — number of parallel processors (`M >= 1` in the PCS model);
* `D`      — distinguished-point spacing (`D >= 1`, one DP per `D` walk steps);
* `N_DP`   — number of distinguished points stored in the central server;
* `W_par`  — total parallel work, i.e. number of group operations;
* `C_comm` — communication/transmission cost charged per stored DP;
* `W_tot`  — communication-adjusted total work.

Hypotheses:
* `1 <= D`;
* `r <= W_par^2`          (birthday / parallel collision floor);
* `W_par <= D * N_DP`     (each stored DP accounts for at most `D` work);
* `M * D <= W_par`        (each processor can emit at most one DP per `D` steps);
* `W_par + C_comm * N_DP <= W_tot` (bandwidth accounting).

Conclusions (`ECDLP.R1123.H2`):
1. `r <= (D * N_DP)^2` — storage-spacing conservation;
2. `M <= N_DP` — minimum central-server DP buffer scales with processor count;
3. `(D + C_comm)^2 * r <= (D * W_tot)^2` — communication-adjusted total-work
   floor, equivalent to `D * W_tot >= (D + C_comm) * sqrt(r)`.

All proofs use only natural-number arithmetic with zero `sorry` and no custom
axioms.
-/

namespace ECDLP.R1123

/-- Monotonicity of squaring on the natural numbers. -/
theorem sq_mono {a b : ℕ} (h : a ≤ b) : a ^ 2 ≤ b ^ 2 :=
  Nat.pow_le_pow_left h 2

/-- Storage-spacing conservation: `r <= W_par^2` and `W_par <= D * N_DP`
imply `r <= (D * N_DP)^2`. -/
theorem storage_spacing_conservation
    (r D N_DP W_par : ℕ)
    (hr : r ≤ W_par ^ 2)
    (hWpar : W_par ≤ D * N_DP) :
    r ≤ (D * N_DP) ^ 2 :=
  le_trans hr (sq_mono hWpar)

/-- Processor-buffer floor: `M * D <= W_par <= D * N_DP` with `D >= 1`
implies `M <= N_DP` by cancellation of the positive factor `D`. -/
theorem processor_buffer_floor
    (M D N_DP W_par : ℕ)
    (hD : 1 ≤ D)
    (hWpar : W_par ≤ D * N_DP)
    (hM : M * D ≤ W_par) :
    M ≤ N_DP := by
  have hpos : 0 < D := Nat.lt_of_lt_of_le Nat.zero_lt_one hD
  have hmd : D * M ≤ D * N_DP := by
    calc
      D * M = M * D := Nat.mul_comm D M
      _ ≤ W_par := hM
      _ ≤ D * N_DP := hWpar
  exact Nat.le_of_mul_le_mul_left hmd hpos

/-- Core bandwidth inequality: under `W_par <= D * N_DP` and
`W_par + C_comm * N_DP <= W_tot`, one has
`(D + C_comm) * W_par <= D * W_tot`. -/
theorem bandwidth_factor
    (D N_DP W_par Ccomm W_tot : ℕ)
    (hWpar : W_par ≤ D * N_DP)
    (hWtot : W_par + Ccomm * N_DP ≤ W_tot) :
    (D + Ccomm) * W_par ≤ D * W_tot := by
  have hcomm : Ccomm * W_par ≤ Ccomm * (D * N_DP) :=
    Nat.mul_le_mul_left Ccomm hWpar
  have hsum : D * W_par + Ccomm * W_par ≤ D * W_par + Ccomm * (D * N_DP) :=
    Nat.add_le_add_left hcomm (D * W_par)
  have hfac : D * W_par + Ccomm * (D * N_DP) = D * (W_par + Ccomm * N_DP) := by
    ring
  have hmono : D * (W_par + Ccomm * N_DP) ≤ D * W_tot :=
    Nat.mul_le_mul_left D hWtot
  calc
    (D + Ccomm) * W_par = D * W_par + Ccomm * W_par := by ring
    _ ≤ D * W_par + Ccomm * (D * N_DP) := hsum
    _ = D * (W_par + Ccomm * N_DP) := hfac
    _ ≤ D * W_tot := hmono

/-- Communication-adjusted total-work floor:
`(D + C_comm)^2 * r <= (D * W_tot)^2`. -/
theorem communication_work_floor
    (r D N_DP W_par Ccomm W_tot : ℕ)
    (hr : r ≤ W_par ^ 2)
    (hWpar : W_par ≤ D * N_DP)
    (hWtot : W_par + Ccomm * N_DP ≤ W_tot) :
    (D + Ccomm) ^ 2 * r ≤ (D * W_tot) ^ 2 := by
  have hkey : (D + Ccomm) * W_par ≤ D * W_tot :=
    bandwidth_factor D N_DP W_par Ccomm W_tot hWpar hWtot
  have hsq : ((D + Ccomm) * W_par) ^ 2 ≤ (D * W_tot) ^ 2 :=
    Nat.pow_le_pow_left hkey 2
  have hmul : (D + Ccomm) ^ 2 * r ≤ (D + Ccomm) ^ 2 * W_par ^ 2 :=
    Nat.mul_le_mul_left ((D + Ccomm) ^ 2) hr
  have hid : (D + Ccomm) ^ 2 * W_par ^ 2 = ((D + Ccomm) * W_par) ^ 2 := by
    ring
  calc
    (D + Ccomm) ^ 2 * r ≤ (D + Ccomm) ^ 2 * W_par ^ 2 := hmul
    _ = ((D + Ccomm) * W_par) ^ 2 := hid
    _ ≤ (D * W_tot) ^ 2 := hsq

/-- R1123 Step 2: central-server distinguished-point storage and bandwidth
conservation for general prime-field elliptic curves. Combines the three
clauses into a single conjunction. -/
theorem H2
    (r M D N_DP W_par Ccomm W_tot : ℕ)
    (hD : 1 ≤ D)
    (hr : r ≤ W_par ^ 2)
    (hWpar : W_par ≤ D * N_DP)
    (hM : M * D ≤ W_par)
    (hWtot : W_par + Ccomm * N_DP ≤ W_tot) :
    r ≤ (D * N_DP) ^ 2 ∧
      M ≤ N_DP ∧
      (D + Ccomm) ^ 2 * r ≤ (D * W_tot) ^ 2 := by
  refine ⟨?_, ?_, ?_⟩
  · exact storage_spacing_conservation r D N_DP W_par hr hWpar
  · exact processor_buffer_floor M D N_DP W_par hD hWpar hM
  · exact communication_work_floor r D N_DP W_par Ccomm W_tot hr hWpar hWtot

/-- Alias of `ECDLP.R1123.H2` under the wave `main` naming convention. -/
theorem main
    (r M D N_DP W_par Ccomm W_tot : ℕ)
    (hD : 1 ≤ D)
    (hr : r ≤ W_par ^ 2)
    (hWpar : W_par ≤ D * N_DP)
    (hM : M * D ≤ W_par)
    (hWtot : W_par + Ccomm * N_DP ≤ W_tot) :
    r ≤ (D * N_DP) ^ 2 ∧
      M ≤ N_DP ∧
      (D + Ccomm) ^ 2 * r ≤ (D * W_tot) ^ 2 :=
  H2 r M D N_DP W_par Ccomm W_tot hD hr hWpar hM hWtot

/-- Zero-filtering specialization: at DP spacing `D = 1`, storage collapses
to `N_DP >= M` and `N_DP^2 >= r`. -/
theorem zero_filtering_collapse
    (r M N_DP W_par Ccomm W_tot : ℕ)
    (hr : r ≤ W_par ^ 2)
    (hWpar : W_par ≤ N_DP)
    (hM : M ≤ W_par)
    (hWtot : W_par + Ccomm * N_DP ≤ W_tot) :
    r ≤ N_DP ^ 2 ∧ M ≤ N_DP ∧
      (1 + Ccomm) ^ 2 * r ≤ W_tot ^ 2 := by
  have h := H2 r M 1 N_DP W_par Ccomm W_tot (by omega) hr (by simpa using hWpar)
    (by simpa using hM) hWtot
  simpa using h

/-- No-communication specialization: when `C_comm = 0`, the floor reduces to
`D^2 * r <= (D * W_tot)^2`, i.e. communication-free total work satisfies
`r <= W_tot^2`. -/
theorem no_communication_floor
    (r M D N_DP W_par W_tot : ℕ)
    (hD : 1 ≤ D)
    (hr : r ≤ W_par ^ 2)
    (hWpar : W_par ≤ D * N_DP)
    (hM : M * D ≤ W_par)
    (hWtot : W_par ≤ W_tot) :
    r ≤ (D * N_DP) ^ 2 ∧ M ≤ N_DP ∧ D ^ 2 * r ≤ (D * W_tot) ^ 2 := by
  have h := H2 r M D N_DP W_par 0 W_tot hD hr hWpar hM (by simpa using hWtot)
  simpa using h

end ECDLP.R1123

-- Endpoint abbreviations matching task names `ECDLP.R1123.H2` and
-- `ECDLP.R1123.main`.
theorem ECDLP_R1123_H2
    (r M D N_DP W_par Ccomm W_tot : ℕ)
    (hD : 1 ≤ D)
    (hr : r ≤ W_par ^ 2)
    (hWpar : W_par ≤ D * N_DP)
    (hM : M * D ≤ W_par)
    (hWtot : W_par + Ccomm * N_DP ≤ W_tot) :
    r ≤ (D * N_DP) ^ 2 ∧
      M ≤ N_DP ∧
      (D + Ccomm) ^ 2 * r ≤ (D * W_tot) ^ 2 :=
  ECDLP.R1123.H2 r M D N_DP W_par Ccomm W_tot hD hr hWpar hM hWtot

theorem ECDLP_R1123_main
    (r M D N_DP W_par Ccomm W_tot : ℕ)
    (hD : 1 ≤ D)
    (hr : r ≤ W_par ^ 2)
    (hWpar : W_par ≤ D * N_DP)
    (hM : M * D ≤ W_par)
    (hWtot : W_par + Ccomm * N_DP ≤ W_tot) :
    r ≤ (D * N_DP) ^ 2 ∧
      M ≤ N_DP ∧
      (D + Ccomm) ^ 2 * r ≤ (D * W_tot) ^ 2 :=
  ECDLP.R1123.H2 r M D N_DP W_par Ccomm W_tot hD hr hWpar hM hWtot
