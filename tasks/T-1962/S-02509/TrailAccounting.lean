import Mathlib

namespace TrailAccounting

/-- Finite probability model: a trail of `n` steps is a Boolean list, each step independently
distinguished (`true`) with probability `θ`.  `Ex θ n f` is the expectation of `f` over `{true,false}^n`
under the product (Bernoulli(θ)) measure, defined by conditioning on the first step. -/
def Ex (θ : ℚ) : ℕ → (List Bool → ℚ) → ℚ
  | 0, f => f []
  | n + 1, f => θ * Ex θ n (fun l => f (true :: l)) + (1 - θ) * Ex θ n (fun l => f (false :: l))

/-- steps walked before the trail stops: index of the first DP, capped at the list length (`min(T,N)`) -/
def trailLen : List Bool → ℕ
  | [] => 0
  | true :: _ => 1
  | false :: l => 1 + trailLen l

/-- one DP arrival iff some step is distinguished -/
def arr : List Bool → ℚ
  | [] => 0
  | true :: _ => 1
  | false :: l => arr l

/-- number of distinguished steps if the walker keeps walking after a DP -/
def cnt : List Bool → ℚ
  | [] => 0
  | true :: l => 1 + cnt l
  | false :: l => cnt l

section
variable {θ : ℚ}

theorem Ex_const (n : ℕ) (c : ℚ) : Ex θ n (fun _ => c) = c := by
  induction n generalizing c with
  | zero => rfl
  | succ n ih => simp only [Ex, ih]; ring

theorem Ex_add (n : ℕ) (f g : List Bool → ℚ) : Ex θ n (fun l => f l + g l) = Ex θ n f + Ex θ n g := by
  induction n generalizing f g with
  | zero => rfl
  | succ n ih => simp only [Ex]; rw [ih (fun l => f (true :: l)) (fun l => g (true :: l)), ih (fun l => f (false :: l)) (fun l => g (false :: l))]; ring

theorem Ex_smul (n : ℕ) (c : ℚ) (f : List Bool → ℚ) : Ex θ n (fun l => c * f l) = c * Ex θ n f := by
  induction n generalizing f with
  | zero => rfl
  | succ n ih => simp only [Ex]; rw [ih (fun l => f (true :: l)), ih (fun l => f (false :: l))]; ring

theorem Ex_mono (n : ℕ) (h0 : 0 ≤ θ) (h1 : θ ≤ 1) (f g : List Bool → ℚ) (h : ∀ l, f l ≤ g l) :
    Ex θ n f ≤ Ex θ n g := by
  induction n generalizing f g with
  | zero => exact h []
  | succ n ih =>
    simp only [Ex]
    have a := ih (fun l => f (true :: l)) (fun l => g (true :: l)) (fun l => h _)
    have b := ih (fun l => f (false :: l)) (fun l => g (false :: l)) (fun l => h _)
    nlinarith [mul_le_mul_of_nonneg_left a h0, mul_le_mul_of_nonneg_left b (sub_nonneg.mpr h1)]

/-- expected number of steps of a trail truncated at `N`: `θ * E[min(T,N)] = 1 - (1-θ)^N` -/
theorem E_len (N : ℕ) : θ * Ex θ N (fun l => (trailLen l : ℚ)) = 1 - (1 - θ) ^ N := by
  induction N with
  | zero => simp [Ex, trailLen]
  | succ n ih =>
    have h1 : Ex θ n (fun l => ((trailLen (true :: l) : ℕ) : ℚ)) = 1 := by
      simp only [trailLen]; push_cast; exact Ex_const n 1
    have h2 : Ex θ n (fun l => ((trailLen (false :: l) : ℕ) : ℚ)) = 1 + Ex θ n (fun l => (trailLen l : ℚ)) := by
      simp only [trailLen]; push_cast
      rw [Ex_add, Ex_const]
    simp only [Ex]
    rw [h1, h2]
    rw [pow_succ]
    linear_combination (1 - θ) * ih

/-- `E[min(T,N)] = (1-(1-θ)^N)/θ` -/
theorem E_len_eq (hθ : θ ≠ 0) (N : ℕ) :
    Ex θ N (fun l => (trailLen l : ℚ)) = (1 - (1 - θ) ^ N) / θ := by
  rw [eq_div_iff hθ, mul_comm]; exact E_len N

/-- probability of at least one DP within `N` steps -/
theorem E_arr (N : ℕ) : Ex θ N arr = 1 - (1 - θ) ^ N := by
  induction N with
  | zero => simp [Ex, arr]
  | succ n ih =>
    have h1 : Ex θ n (fun l => arr (true :: l)) = 1 := by simp only [arr]; exact Ex_const n 1
    have h2 : Ex θ n (fun l => arr (false :: l)) = Ex θ n arr := by simp only [arr]
    simp only [Ex]; rw [h1, h2, ih, pow_succ]; ring

/-- arrivals per trail equal `θ` times the expected steps per trail (Wald-type identity) -/
theorem arrivals_eq_theta_steps (N : ℕ) : Ex θ N arr = θ * Ex θ N (fun l => (trailLen l : ℚ)) := by
  rw [E_arr, E_len]

/-- if the walker keeps walking after a DP, the expected number of DPs in `N` steps is `N θ` -/
theorem E_cnt (N : ℕ) : Ex θ N cnt = N * θ := by
  induction N with
  | zero => simp [Ex, cnt]
  | succ n ih =>
    have h1 : Ex θ n (fun l => cnt (true :: l)) = 1 + Ex θ n cnt := by
      simp only [cnt]; rw [Ex_add, Ex_const]
    have h2 : Ex θ n (fun l => cnt (false :: l)) = Ex θ n cnt := by simp only [cnt]
    simp only [Ex]; rw [h1, h2, ih]; push_cast; ring

/-- total probability mass is one -/
theorem Ex_one (N : ℕ) : Ex θ N (fun _ => 1) = 1 := Ex_const N 1

/-- explicit probability-mass form: `sum_{k<M} (k+1) θ q^k + (M+1) q^M = (1-q^(M+1))/θ` -/
theorem pmf_form (hθ : θ ≠ 0) (M : ℕ) :
    (∑ k ∈ Finset.range M, ((k : ℚ) + 1) * θ * (1 - θ) ^ k) + ((M : ℚ) + 1) * (1 - θ) ^ M
      = (1 - (1 - θ) ^ (M + 1)) / θ := by
  induction M with
  | zero => field_simp; ring
  | succ n ih =>
    rw [Finset.sum_range_succ]
    have : (∑ k ∈ Finset.range n, ((k : ℚ) + 1) * θ * (1 - θ) ^ k) = (1 - (1 - θ) ^ (n + 1)) / θ - ((n : ℚ) + 1) * (1 - θ) ^ n := by
      linarith
    rw [this]
    push_cast
    field_simp
    ring

/-- the expected truncated length never exceeds `N` and never exceeds `1/θ` (for `0 < θ <= 1`) -/
theorem E_len_le (h0 : 0 < θ) (h1 : θ ≤ 1) (N : ℕ) :
    Ex θ N (fun l => (trailLen l : ℚ)) ≤ N ∧ Ex θ N (fun l => (trailLen l : ℚ)) ≤ 1 / θ := by
  have e := E_len_eq h0.ne' N
  have hq0 : 0 ≤ (1 - θ) := by linarith
  constructor
  · rw [e, div_le_iff₀ h0]
    have h := one_add_mul_le_pow (a := -θ) (by linarith) N
    have h' : 1 + (N : ℚ) * (-θ) ≤ (1 - θ) ^ N := by simpa [sub_eq_add_neg] using h
    linarith
  · rw [e]
    apply div_le_div_of_nonneg_right _ h0.le
    have : 0 ≤ (1 - θ) ^ N := pow_nonneg hq0 N
    linarith

end

/-! ### `m` independent trails -/

/-- expectation over `m` independent trails of length `N` (a list of `m` Boolean lists) -/
def Exm (θ : ℚ) (N : ℕ) : ℕ → (List (List Bool) → ℚ) → ℚ
  | 0, g => g []
  | m + 1, g => Ex θ N (fun s => Exm θ N m (fun rest => g (s :: rest)))

theorem Exm_const {θ : ℚ} (N m : ℕ) (c : ℚ) : Exm θ N m (fun _ => c) = c := by
  induction m generalizing c with
  | zero => rfl
  | succ m ih => simp only [Exm]; simp only [ih]; exact Ex_const N c

theorem Exm_add {θ : ℚ} (N m : ℕ) (f g : List (List Bool) → ℚ) :
    Exm θ N m (fun t => f t + g t) = Exm θ N m f + Exm θ N m g := by
  induction m generalizing f g with
  | zero => rfl
  | succ m ih =>
    simp only [Exm]
    rw [← Ex_add]; congr 1; funext s; exact ih _ _

/-- expected total steps over `m` independent truncated trails is `m * E[T_N]` -/
theorem Exm_steps {θ : ℚ} (N m : ℕ) :
    Exm θ N m (fun ts => ((ts.map trailLen).sum : ℕ)) = m * Ex θ N (fun l => (trailLen l : ℚ)) := by
  induction m with
  | zero => simp [Exm]
  | succ m ih =>
    simp only [Exm]
    have : ∀ s : List Bool, Exm θ N m (fun rest => (((s :: rest).map trailLen).sum : ℕ)) =
        (trailLen s : ℚ) + Exm θ N m (fun rest => ((rest.map trailLen).sum : ℕ)) := by
      intro s
      simp only [List.map_cons, List.sum_cons]; push_cast
      rw [Exm_add, Exm_const]
    simp only [this]
    rw [Ex_add, Ex_const, ih]; push_cast; ring

/-- expected total DP arrivals over `m` trails: `m (1-(1-θ)^N) = θ * (expected total steps)` -/
theorem Exm_arrivals {θ : ℚ} (N m : ℕ) :
    Exm θ N m (fun ts => (ts.map arr).sum) = m * (1 - (1 - θ) ^ N) := by
  induction m with
  | zero => simp [Exm]
  | succ m ih =>
    simp only [Exm]
    have : ∀ s : List Bool, Exm θ N m (fun rest => ((s :: rest).map arr).sum) =
        arr s + Exm θ N m (fun rest => (rest.map arr).sum) := by
      intro s
      simp only [List.map_cons, List.sum_cons]
      rw [Exm_add, Exm_const]
    simp only [this]
    rw [Ex_add, Ex_const, ih, E_arr]; push_cast; ring

theorem Exm_arrivals_eq_theta_steps {θ : ℚ} (N m : ℕ) :
    Exm θ N m (fun ts => (ts.map arr).sum) = θ * Exm θ N m (fun ts => ((ts.map trailLen).sum : ℕ)) := by
  rw [Exm_arrivals, Exm_steps, ← mul_assoc, mul_comm θ, mul_assoc, E_len]

/-- the DP density `θ = 2^-DB` instance -/
theorem E_len_dp (DB N : ℕ) :
    Ex ((1 : ℚ) / 2 ^ DB) N (fun l => (trailLen l : ℚ)) = 2 ^ DB * (1 - (1 - 1 / 2 ^ DB) ^ N) := by
  rw [E_len_eq (by positivity)]
  field_simp

end TrailAccounting
