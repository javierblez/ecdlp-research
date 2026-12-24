import Mathlib

namespace ECDLP.PippengerGLVMSM

/-! ### Part 1: Pippenger Bucket Triangle-Sum & Horner Window Correctness -/

/-- Direct weighted sum of buckets `∑_{b=1}^{K} b • B(b)` in any `AddCommGroup`. -/
def bucketWeightedSum {G : Type*} [AddCommGroup G] (B : ℕ → G) : ℕ → G
  | 0 => 0
  | k + 1 => bucketWeightedSum B k + ((k + 1 : ℕ) • B (k + 1))

/-- Plain sum of buckets `∑_{b=1}^{K} B(b)`. -/
def bucketPlainSum {G : Type*} [AddCommGroup G] (B : ℕ → G) : ℕ → G
  | 0 => 0
  | k + 1 => bucketPlainSum B k + B (k + 1)

/-- Pippenger descending running-sum reduction from bucket `K` down to `1`:
    maintains `(running, acc)` where at step `b`, `running' = running + B(b)` and
    `acc' = acc + running'`. -/
def pippengerReduceAux {G : Type*} [AddCommGroup G] (B : ℕ → G) : ℕ → G → G → G
  | 0, _, acc => acc
  | k + 1, running, acc =>
    let running' := running + B (k + 1)
    pippengerReduceAux B k running' (acc + running')

def pippengerReduce {G : Type*} [AddCommGroup G] (B : ℕ → G) (K : ℕ) : G :=
  pippengerReduceAux B K 0 0

/-- Exact invariant for Pippenger's descending running-sum bucket reduction:
    `pippengerReduceAux B k r acc = acc + k • r + bucketWeightedSum B k`. -/
theorem pippenger_reduce_aux_invariant {G : Type*} [AddCommGroup G]
    (B : ℕ → G) (k : ℕ) (r acc : G) :
    pippengerReduceAux B k r acc = acc + k • r + bucketWeightedSum B k := by
  induction k generalizing r acc with
  | zero =>
    simp [pippengerReduceAux, bucketWeightedSum]
  | succ m ih =>
    simp only [pippengerReduceAux, bucketWeightedSum]
    rw [ih (r + B (m + 1)) (acc + (r + B (m + 1)))]
    rw [smul_add, succ_nsmul, succ_nsmul]
    abel

/-- Exact correctness of Pippenger's triangle-sum bucket reduction:
    `pippengerReduce B K = ∑_{b=1}^{K} b • B(b)` for every `K : ℕ` and any `AddCommGroup`. -/
theorem pippenger_triangle_sum_correct {G : Type*} [AddCommGroup G]
    (B : ℕ → G) (K : ℕ) :
    pippengerReduce B K = bucketWeightedSum B K := by
  unfold pippengerReduce
  rw [pippenger_reduce_aux_invariant]
  simp

/-- Horner window accumulation for radix `R = 2^c` across MSB-first window sums `ws`. -/
def hornerWindows {G : Type*} [AddCommGroup G] (R : ℕ) (acc : G) : List G → G
  | [] => acc
  | w :: rest => hornerWindows R (R • acc + w) rest

/-- Direct radix-`R` evaluation of MSB-first window sums `∑_i R^(len - 1 - i) • w_i`. -/
def evalWindows {G : Type*} [AddCommGroup G] (R : ℕ) : List G → G
  | [] => 0
  | w :: rest => (R ^ rest.length) • w + evalWindows R rest

theorem pippenger_horner_invariant {G : Type*} [AddCommGroup G]
    (R : ℕ) (ws : List G) (acc : G) :
    hornerWindows R acc ws = (R ^ ws.length) • acc + evalWindows R ws := by
  induction ws generalizing acc with
  | nil =>
    simp [hornerWindows, evalWindows]
  | cons w rest ih =>
    simp only [hornerWindows, evalWindows, List.length_cons]
    rw [ih (R • acc + w), smul_add, ← mul_nsmul, pow_succ']
    abel

theorem pippenger_window_horner_correct {G : Type*} [AddCommGroup G]
    (R : ℕ) (ws : List G) :
    hornerWindows R 0 ws = evalWindows R ws := by
  rw [pippenger_horner_invariant]
  simp

/-! ### Part 2: 2D GLV-Split MSM Equivalence & Doubling Halving -/

/-- Single signed 2D GLV-split term equivalence in any `AddCommGroup`:
    if `r • P = 0`, `phi P = lam • P`, `s1 = sg1 * a1`, `s2 = sg2 * a2`, and
    `r ∣ (s - (s1 + lam * s2))`, then `a1 • (sg1 • P) + a2 • (sg2 • phi P) = s • P`. -/
theorem glv_msm_term_equiv {G : Type*} [AddCommGroup G]
    {r lam s s1 s2 sg1 sg2 a1 a2 : ℤ} {P : G} (phi : G →+ G)
    (hord : r • P = 0) (hphi : phi P = lam • P)
    (hs1 : s1 = sg1 * a1) (hs2 : s2 = sg2 * a2)
    (hglv : r ∣ (s - (s1 + lam * s2))) :
    a1 • (sg1 • P) + a2 • (sg2 • phi P) = s • P := by
  rcases hglv with ⟨q, hq⟩
  have hs : s = (s1 + lam * s2) + q * r := by linear_combination hq
  have hqr : (q * r) • P = 0 := by rw [mul_zsmul, hord, zsmul_zero]
  have h1 : a1 • (sg1 • P) = s1 • P := by
    rw [← mul_zsmul, mul_comm a1 sg1, ← hs1]
  have h2 : a2 • (sg2 • phi P) = (lam * s2) • P := by
    rw [hphi, ← mul_zsmul, ← mul_zsmul]
    congr 1
    rw [hs2]
    ring
  rw [h1, h2, ← add_zsmul]
  conv_rhs => rw [hs, add_zsmul, hqr, add_zero]

/-- Direct multi-scalar multiplication over an arbitrary list of `(scalar, point)` pairs. -/
def msmList {G : Type*} [AddCommGroup G] : List (ℤ × G) → G
  | [] => 0
  | (s, P) :: rest => s • P + msmList rest

/-- 2D GLV-split MSM over an arbitrary list of `(s1, s2, P)` triples. -/
def glvMsmList {G : Type*} [AddCommGroup G] (phi : G →+ G) : List (ℤ × ℤ × G) → G
  | [] => 0
  | (s1, s2, P) :: rest => (s1 • P + s2 • phi P) + glvMsmList phi rest

/-- Exact arbitrary-length MSM equivalence between `M`-point full-scalar MSM and
    `2M`-term 2D GLV-split MSM. -/
theorem glv_msm_list_equiv {G : Type*} [AddCommGroup G]
    (phi : G →+ G) {r lam : ℤ}
    (xs : List (ℤ × ℤ × ℤ × G))
    (hvalid : ∀ e ∈ xs,
      r • e.2.2.2 = 0 ∧
      phi e.2.2.2 = lam • e.2.2.2 ∧
      r ∣ (e.1 - (e.2.1 + lam * e.2.2.1))) :
    glvMsmList phi (xs.map fun e => (e.2.1, e.2.2.1, e.2.2.2)) =
      msmList (xs.map fun e => (e.1, e.2.2.2)) := by
  induction xs with
  | nil =>
    simp [glvMsmList, msmList]
  | cons entry rest ih =>
    rcases entry with ⟨s, s1, s2, P⟩
    have hhead := hvalid (s, s1, s2, P) (by simp)
    have htail : ∀ e ∈ rest,
        r • e.2.2.2 = 0 ∧
        phi e.2.2.2 = lam • e.2.2.2 ∧
        r ∣ (e.1 - (e.2.1 + lam * e.2.2.1)) :=
      fun e he => hvalid e (by simp [he])
    simp only [List.map_cons, glvMsmList, msmList]
    have hterm : s1 • P + s2 • phi P = s • P := by
      have h := glv_msm_term_equiv phi hhead.1 hhead.2.1
        (sg1 := 1) (a1 := s1) (sg2 := 1) (a2 := s2)
        (by ring) (by ring) hhead.2.2
      simpa only [one_zsmul] using h
    rw [hterm, ih htail]

/-- Exact Pippenger doubling counts for `256`-bit vs `128`-bit GLV-split scalars
    across window sizes `c ∈ {2, 3, 4}`:
    window count `W(B, c) = (B + c - 1) / c` and Horner doublings `(W - 1) * c`
    halve under 2D GLV (`254 -> 126`, `255 -> 126`, `252 -> 124`). -/
theorem glv_pippenger_doubling_halving :
    ((256 + 2 - 1) / 2 - 1) * 2 = 254 ∧ ((128 + 2 - 1) / 2 - 1) * 2 = 126 ∧
    ((256 + 3 - 1) / 3 - 1) * 3 = 255 ∧ ((128 + 3 - 1) / 3 - 1) * 3 = 126 ∧
    ((256 + 4 - 1) / 4 - 1) * 4 = 252 ∧ ((128 + 4 - 1) / 4 - 1) * 4 = 124 := by
  norm_num

/-- `j = 0` secp256k1 CM endomorphism `(x, y) ↦ (ω * x, y)` preserves `y^2 = x^3 + 7`. -/
theorem secp256k1_cm_curve_inv {R : Type*} [CommRing R] {ω x y : R}
    (hω : ω ^ 2 + ω + 1 = 0) (hon : y ^ 2 = x ^ 3 + 7) :
    y ^ 2 = (ω * x) ^ 3 + 7 := by
  have h3 : ω ^ 3 = 1 := by linear_combination (ω - 1) * hω
  linear_combination hon - x ^ 3 * h3

end ECDLP.PippengerGLVMSM
