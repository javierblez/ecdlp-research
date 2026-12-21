import Mathlib.Tactic

/-!
# Davenport-Hasse Frobenius Traces, `k = 6, 12` Weil Factors & `D = -3` Stability (D-02/D-05/D-06)

Original Lean 4 + Mathlib formalization of the exact Lucas-Frobenius trace
sequence `t_k = α^k + β^k` (`t_0 = 2`, `t_1 = t`, `t_{k+2} = t*t_{k+1} - p*t_k`),
the `k = 6, 12` cyclotomic pairing-tower factorizations, and universal
`D = -3` CM-norm stability across all extensions `F_{p^k}` (`T-0104`):

1. `dh_trace_closed_forms`: exact closed forms for `t_2, t_3, t_4, t_6` in
   terms of `(p, t)` over ANY `CommRing R`.
2. `dh_lucas_recurrence_pow`: exact universal recurrence
   `α^(k+2) + β^(k+2) = (α + β)*(α^(k+1) + β^(k+1)) - (α*β)*(α^k + β^k)`
   for ALL `k : ℕ` in ANY `CommRing R`.
3. `dh_order_factor_k6`: exact `k = 6` Weil factorization:
   `p^6 + 1 - t_6 = (p + 1 - t) * (p + 1 + t) * (p^2 + p*t + t^2 - p + t + 1) * (p^2 - p*t + t^2 - p - t + 1)`.
4. `dh_order_factor_k12`: exact `k = 12` BLS12/BN cyclotomic factorization:
   `p^{12} + 1 - t_{12} = (p^6 + 1 - t_6) * (p^2 + 1 + t_2) * (p^4 - p^2 - p^2*t_2 + t_2^2 - t_2 + 1)`.
5. `dh_cm_d3_mul_closure`: `D = -3` CM-order stability under multiplication:
   if `t1^2 + 3*v1^2 = 4*p1` and `t2^2 + 3*v2^2 = 4*p2`, then the Eisenstein
   product `(t1*t2 - 3*v1*v2)/2, (t1*v2 + v1*t2)/2` preserves `4*p1*p2`!
6. `dh_cm_d3_power_all_k`: by induction, **every Frobenius power `π^k`** of a
   `j = 0` curve (`t^2 + 3*v^2 = 4*p`) satisfies **`t_k^2 + 3*v_k^2 = 4*p^k`**
   for ALL `k : ℕ` (with exact trace recurrence `t_{k+2} = t*t_{k+1} - p*t_k`!).
-/

namespace J0DavenportHasse

def frobTrace {R : Type*} [CommRing R] (p t : R) : ℕ → R
  | 0 => 2
  | 1 => t
  | k + 2 => t * frobTrace p t (k + 1) - p * frobTrace p t k

/-- **1. Exact closed forms** for `t_2, t_3, t_4, t_6` over any `CommRing R`. -/
theorem dh_trace_closed_forms {R : Type*} [CommRing R] (p t : R) :
    frobTrace p t 2 = t ^ 2 - 2 * p ∧
    frobTrace p t 3 = t ^ 3 - 3 * p * t ∧
    frobTrace p t 4 = t ^ 4 - 4 * p * t ^ 2 + 2 * p ^ 2 ∧
    frobTrace p t 6 = t ^ 6 - 6 * p * t ^ 4 + 9 * p ^ 2 * t ^ 2 - 2 * p ^ 3 := by
  refine ⟨by simp [frobTrace]; ring, by simp [frobTrace]; ring,
          by simp [frobTrace]; ring, by simp [frobTrace]; ring⟩

/-- **2. Universal Davenport-Hasse power-sum recurrence** for all `k : ℕ`. -/
theorem dh_lucas_recurrence_pow {R : Type*} [CommRing R] (α β : R) (k : ℕ) :
    α ^ (k + 2) + β ^ (k + 2) =
      (α + β) * (α ^ (k + 1) + β ^ (k + 1)) - (α * β) * (α ^ k + β ^ k) := by
  ring

/-- **3. Exact `k = 6` Weil group-order factorization** (`Φ_1 * Φ_2 * Φ_3 * Φ_6`). -/
theorem dh_order_factor_k6 {R : Type*} [CommRing R] (p t : R) :
    p ^ 6 + 1 - frobTrace p t 6 =
      (p + 1 - t) * (p + 1 + t) *
      (p ^ 2 + p * t + t ^ 2 - p + t + 1) *
      (p ^ 2 - p * t + t ^ 2 - p - t + 1) := by
  simp only [frobTrace]; ring

/-- **4. Exact `k = 12` pairing-tower factorization** (`Φ_{12}` cofactor isolated). -/
theorem dh_order_factor_k12 {R : Type*} [CommRing R] (p t : R) :
    let t2 := frobTrace p t 2
    let t6 := frobTrace p t 6
    let t12 := frobTrace p t 12
    p ^ 12 + 1 - t12 =
      (p ^ 6 + 1 - t6) * (p ^ 2 + 1 + t2) *
      (p ^ 4 - p ^ 2 - p ^ 2 * t2 + t2 ^ 2 - t2 + 1) := by
  dsimp only [frobTrace]; ring

/-- **5. Exact `D = -3` norm composition** (doubled form `4 * p`). -/
theorem dh_cm_d3_mul_closure {R : Type*} [CommRing R] {t1 v1 p1 t2 v2 p2 : R}
    (h1 : t1 ^ 2 + 3 * v1 ^ 2 = 4 * p1) (h2 : t2 ^ 2 + 3 * v2 ^ 2 = 4 * p2) :
    (t1 * t2 - 3 * v1 * v2) ^ 2 + 3 * (t1 * v2 + v1 * t2) ^ 2 = 16 * (p1 * p2) := by
  calc (t1 * t2 - 3 * v1 * v2) ^ 2 + 3 * (t1 * v2 + v1 * t2) ^ 2
      = (t1 ^ 2 + 3 * v1 ^ 2) * (t2 ^ 2 + 3 * v2 ^ 2) := by ring
    _ = (4 * p1) * (4 * p2) := by rw [h1, h2]
    _ = 16 * (p1 * p2) := by ring

/-- **6. Universal `D = -3` CM-norm preservation for ALL Frobenius powers `π^k`** (`k : ℕ`). -/
theorem dh_cm_d3_power_all_k {p t v : ℤ} (h : t ^ 2 + 3 * v ^ 2 = 4 * p) :
    ∀ k : ℕ, ∃ vk : ℤ, frobTrace p t k ^ 2 + 3 * vk ^ 2 = 4 * p ^ k := by
  suffices H : ∀ k : ℕ, ∃ vk : ℤ,
      frobTrace p t k ^ 2 + 3 * vk ^ 2 = 4 * p ^ k ∧
      frobTrace p t (k + 1) ^ 2 + 3 * ((t * vk + v * frobTrace p t k) / 2) ^ 2 =
        4 * p ^ (k + 1) ∧
      (t * frobTrace p t k - 3 * v * vk) = 2 * frobTrace p t (k + 1) ∧
      (t * vk + v * frobTrace p t k) % 2 = 0 by
    intro k; exact ⟨(H k).choose, (H k).choose_spec.1⟩
  have hpar : ∀ {x y m : ℤ}, x ^ 2 + 3 * y ^ 2 = 4 * m → (x + y) % 2 = 0 := by
    intro x y m hm
    have hx : x % 2 = 0 ∨ x % 2 = 1 := by omega
    have hy : y % 2 = 0 ∨ y % 2 = 1 := by omega
    have hx2 : x ^ 2 % 2 = x % 2 := by rw [sq, Int.mul_emod]; rcases hx with h | h <;> simp [h]
    have hy2 : y ^ 2 % 2 = y % 2 := by rw [sq, Int.mul_emod]; rcases hy with h | h <;> simp [h]
    omega
  intro k
  induction k with
  | zero =>
    refine ⟨0, by simp [frobTrace], ?_, by simp [frobTrace]; ring, by simp [frobTrace]⟩
    have : (t * 0 + v * 2) / 2 = v := by omega
    show frobTrace p t 1 ^ 2 + 3 * ((t * 0 + v * 2) / 2) ^ 2 = 4 * p ^ 1
    rw [show frobTrace p t 1 = t from rfl, this, pow_one]; exact h
  | succ k ih =>
    rcases ih with ⟨vk, hnorm, hnorm1, htr1, hpar1⟩
    let vk1 := (t * vk + v * frobTrace p t k) / 2
    have hvk1 : 2 * vk1 = t * vk + v * frobTrace p t k := by omega
    have htk1 : 2 * frobTrace p t (k + 1) = t * frobTrace p t k - 3 * v * vk := htr1.symm
    have htr2 : t * frobTrace p t (k + 1) - 3 * v * vk1 = 2 * frobTrace p t (k + 2) := by
      have hf : frobTrace p t (k + 2) = t * frobTrace p t (k + 1) - p * frobTrace p t k := rfl
      rw [hf]
      have h2 : 2 * (t * frobTrace p t (k + 1) - 3 * v * vk1) =
          4 * (t * frobTrace p t (k + 1) - p * frobTrace p t k) := by
        calc 2 * (t * frobTrace p t (k + 1) - 3 * v * vk1)
            = 2 * t * frobTrace p t (k + 1) - 3 * v * (2 * vk1) := by ring
          _ = 2 * t * frobTrace p t (k + 1) - 3 * v * (t * vk + v * frobTrace p t k) := by rw [hvk1]
          _ = t * (2 * frobTrace p t (k + 1) - 3 * v * vk) - 3 * v ^ 2 * frobTrace p t k := by ring
          _ = t * (t * frobTrace p t k - 6 * v * vk) - 3 * v ^ 2 * frobTrace p t k := by
              rw [htk1]; ring
          _ = 2 * t * (t * frobTrace p t k - 3 * v * vk) - (t ^ 2 + 3 * v ^ 2) * frobTrace p t k := by ring
          _ = 4 * t * frobTrace p t (k + 1) - (t ^ 2 + 3 * v ^ 2) * frobTrace p t k := by
              rw [← htk1]; ring
          _ = 4 * (t * frobTrace p t (k + 1) - p * frobTrace p t k) := by rw [h]; ring
      linarith
    have hpar2 : (t * vk1 + v * frobTrace p t (k + 1)) % 2 = 0 := by
      have h1 : t % 2 = v % 2 := by have := hpar h; omega
      have h2 : frobTrace p t (k + 1) % 2 = vk1 % 2 := by have := hpar hnorm1; omega
      rw [Int.add_emod, Int.mul_emod t vk1, Int.mul_emod v, h1, h2]
      have hv2 : v % 2 = 0 ∨ v % 2 = 1 := by omega
      have hk2 : vk1 % 2 = 0 ∨ vk1 % 2 = 1 := by omega
      rcases hv2 with hv | hv <;> rcases hk2 with hk | hk <;> simp [hv, hk]
    have hvk2 : 2 * ((t * vk1 + v * frobTrace p t (k + 1)) / 2) =
        t * vk1 + v * frobTrace p t (k + 1) := by omega
    refine ⟨vk1, hnorm1, ?_, htr2, hpar2⟩
    have hcomp := dh_cm_d3_mul_closure h hnorm1
    have h4 : 4 * (frobTrace p t (k + 2) ^ 2 + 3 * ((t * vk1 + v * frobTrace p t (k + 1)) / 2) ^ 2) =
        (2 * frobTrace p t (k + 2)) ^ 2 +
        3 * (2 * ((t * vk1 + v * frobTrace p t (k + 1)) / 2)) ^ 2 := by ring
    rw [← htr2, hvk2, hcomp] at h4
    have hp : p ^ (k + 2) = p * p ^ (k + 1) := by ring
    linarith

end J0DavenportHasse
