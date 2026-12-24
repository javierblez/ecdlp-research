import Mathlib

namespace ECDLP.R983

/-- The truncation of `k` to its lowest `m` base-`q` digits: `k % q^m`. -/
def qAdicPrefix (q m k : ℕ) : ℕ := k % q ^ m

/-- The `m`-th base-`q` digit of `k`: `(k / q^m) % q`. -/
def qAdicDigit (q m k : ℕ) : ℕ := (k / q ^ m) % q

/-- Prime-power top element order: multiplying a point of order `q^e` by
`q^(e-1)` gives an element of order exactly `q`. -/
theorem top_order {G : Type*} [AddCommGroup G] {q e : ℕ} (hq : q.Prime)
    (he : 1 ≤ e) (P : G) (hP : addOrderOf P = q ^ e) :
    addOrderOf ((q ^ (e - 1)) • P) = q := by
  have : Fact q.Prime := ⟨hq⟩
  have hq2 : 2 ≤ q := hq.two_le
  have hpow_neg : q ^ (e - 1) ≠ 0 :=
    pow_ne_zero (e - 1) (Nat.ne_of_gt (lt_of_lt_of_le (by norm_num : 0 < 2) hq2))
  have hqS_zero : q • ((q ^ (e - 1)) • P) = 0 := by
    rw [smul_smul, Nat.mul_comm]
    rw [← Nat.pow_succ]
    have hsucc : (e - 1).succ = e := by omega
    rw [hsucc, ← hP, addOrderOf_nsmul_eq_zero]
  have hS_ne : (q ^ (e - 1)) • P ≠ 0 := by
    intro hzero
    have hdvd : addOrderOf P ∣ q ^ (e - 1) :=
      addOrderOf_dvd_iff_nsmul_eq_zero.mpr hzero
    rw [hP] at hdvd
    have hle := Nat.le_of_dvd (Nat.pos_of_ne_zero hpow_neg) hdvd
    have hlt : q ^ (e - 1) < q ^ e := by
      have hexp : e - 1 < e := by omega
      exact Nat.pow_lt_pow_right hq.one_lt hexp
    omega
  exact (addOrderOf_eq_prime_iff).mpr ⟨hqS_zero, hS_ne⟩

/-- Stage lifting residual identity for prime-power digit extraction. -/
theorem lifting_residual {G : Type*} [AddCommGroup G] {q e : ℕ} (hq : q.Prime)
    (he : 1 ≤ e) (P : G) (hP : addOrderOf P = q ^ e)
    (m k : ℕ) (hm : m < e) :
    (q ^ (e - 1 - m)) •
        (k • P - (qAdicPrefix q m k) • P) =
      (qAdicDigit q m k) • ((q ^ (e - 1)) • P) := by
  have hqpos : 0 < q := hq.pos
  let r := qAdicPrefix q m k
  let K := k / q ^ m
  let d := qAdicDigit q m k
  have hk : k = (q ^ m) * K + r := by
    have := Nat.div_add_mod k (q ^ m)
    simpa [K, r, qAdicPrefix] using this.symm
  have hm_le : m ≤ e - 1 := by omega
  have hpow_split : q ^ m * q ^ (e - 1 - m) = q ^ (e - 1) := by
    rw [← Nat.pow_add]
    congr 1
    omega
  have hdiff : k • P - r • P = ((q ^ m) * K) • P := by
    have hkP : k • P = ((q ^ m) * K) • P + r • P := by
      conv_lhs => rw [hk]
      rw [add_nsmul]
    rw [hkP, add_sub_cancel_right]
  rw [hdiff]
  have hK : K = q * (K / q) + d := by
    have := Nat.div_add_mod K q
    simpa [d, qAdicDigit] using this.symm
  have hcoef : q ^ (e - 1 - m) * ((q ^ m) * K) =
      (q ^ e) * (K / q) + (q ^ (e - 1)) * d := by
    have h1 : q ^ (e - 1 - m) * (q ^ m * K) = q ^ (e - 1) * K := by
      calc
        q ^ (e - 1 - m) * (q ^ m * K)
            = (q ^ (e - 1 - m) * q ^ m) * K := by
                rw [Nat.mul_assoc]
        _ = (q ^ m * q ^ (e - 1 - m)) * K := by
                rw [Nat.mul_comm (q ^ (e - 1 - m)) (q ^ m)]
        _ = q ^ (e - 1) * K := by rw [hpow_split]
    calc
      q ^ (e - 1 - m) * (q ^ m * K)
          = q ^ (e - 1) * K := h1
      _ = q ^ (e - 1) * (q * (K / q) + d) :=
            congrArg (fun x => q ^ (e - 1) * x) hK
      _ = (q ^ (e - 1) * q) * (K / q) + q ^ (e - 1) * d := by ring
      _ = (q ^ e) * (K / q) + q ^ (e - 1) * d := by
            have hpow_e : q ^ (e - 1) * q = q ^ e := by
              rw [← Nat.pow_succ]
              have hsucc : (e - 1).succ = e := by omega
              rw [hsucc]
            rw [hpow_e]
  rw [smul_smul, hcoef]
  have hzero : ((q ^ e) * (K / q)) • P = 0 := by
    rw [Nat.mul_comm, ← smul_smul]
    have hzeroP : (q ^ e) • P = 0 := by
      rw [← hP, addOrderOf_nsmul_eq_zero]
    rw [hzeroP, smul_zero]
  have hsecond : ((q ^ (e - 1)) * d) • P = d • ((q ^ (e - 1)) • P) := by
    rw [Nat.mul_comm, ← smul_smul]
  rw [add_nsmul, hzero, zero_add, hsecond]

/-- Unique base-`q` digit extraction from the order-`q` top element. -/
theorem qAdicDigit_unique {G : Type*} [AddCommGroup G] {q e : ℕ} (hq : q.Prime)
    (he : 1 ≤ e) (P : G) (hP : addOrderOf P = q ^ e)
    (m k d : ℕ) (hdq : d < q)
    (hd : d • ((q ^ (e - 1)) • P) =
      (qAdicDigit q m k) • ((q ^ (e - 1)) • P)) :
    d = qAdicDigit q m k := by
  have hqpos : 0 < q := hq.pos
  have hm_digit : qAdicDigit q m k < q := Nat.mod_lt _ hqpos
  let S : G := (q ^ (e - 1)) • P
  have hSord : addOrderOf S = q := top_order hq he P hP
  have hleq : ∀ a b : ℕ, a < q → b < q → a • S = b • S → a = b := by
    intro a b ha hb hab
    have step : ∀ x y : ℕ, x < q → y < q → y ≤ x → x • S = y • S → x = y := by
      intro x y hx hy hxy hEq
      have hsub : (x - y) • S = 0 := by
        have hsub' : (x - y) • S = x • S - y • S := by
          rw [sub_eq_add_neg]
          exact sub_nsmul S hxy
        rw [hsub', hEq, sub_self]
      have hdvd : q ∣ x - y := by
        have hord := (addOrderOf_dvd_iff_nsmul_eq_zero (x := S)).mpr hsub
        rw [hSord] at hord
        exact hord
      have hlt : x - y < q := lt_of_le_of_lt (Nat.sub_le x y) hx
      rcases Nat.eq_zero_or_pos (x - y) with hz | hpos
      · have hxy' : x ≤ y := Nat.sub_eq_zero_iff_le.mp hz
        exact le_antisymm hxy' hxy
      · have hle' : q ≤ x - y := Nat.le_of_dvd hpos hdvd
        exact absurd hle' (Nat.not_le.mpr hlt)
    by_cases hle : b ≤ a
    · exact step a b ha hb hle hab
    · have hle' : a ≤ b := by omega
      exact (step b a hb ha hle' hab.symm).symm
  exact hleq d (qAdicDigit q m k) hdq hm_digit hd

/-- Base-`q` digit recurrence for prefixes. -/
theorem qAdicPrefix_succ (q m k : ℕ) (hq : 0 < q) :
    qAdicPrefix q (m + 1) k =
      qAdicPrefix q m k + qAdicDigit q m k * q ^ m := by
  unfold qAdicPrefix qAdicDigit
  let r := k % q ^ m
  let K := k / q ^ m
  let d := K % q
  let C := K / q
  have hk : k = q ^ m * K + r := by
    have := Nat.div_add_mod k (q ^ m)
    simpa [r, K] using this.symm
  have hK : K = q * C + d := by
    have := Nat.div_add_mod K q
    simpa [C, d] using this.symm
  have hr_lt : r < q ^ m := Nat.mod_lt k (pow_pos hq m)
  have hd_lt : d < q := Nat.mod_lt K hq
  have hlow_lt : q ^ m * d + r < q ^ m * q := by
    calc
      q ^ m * d + r < q ^ m * d + q ^ m :=
        Nat.add_lt_add_left hr_lt _
      _ = q ^ m * (d + 1) := by ring
      _ ≤ q ^ m * q := Nat.mul_le_mul_left _ (by omega)
  have hk2 : k = q ^ m * (q * C + d) + r := by rw [hk, hK]
  have hk3 : k = (q ^ m * q) * C + (q ^ m * d + r) := by
    rw [hk2]
    ring
  have hmod_eq : k % (q ^ (m + 1)) = q ^ m * d + r := by
    have hp : q ^ (m + 1) = q ^ m * q := Nat.pow_succ q m
    rw [hp]
    rw [show k = (q ^ m * q) * C + (q ^ m * d + r) from hk3]
    rw [Nat.mul_add_mod]
    exact Nat.mod_eq_of_lt hlow_lt
  rw [hmod_eq]
  ring

/-- Full reconstruction of `k mod q^e`. -/
theorem qAdicPrefix_e_eq_mod (q e k : ℕ) :
    k % q ^ e = qAdicPrefix q e k := rfl

/-- Packaged ECDLP.R983.H1. -/
theorem H1 {G : Type*} [AddCommGroup G] {q e : ℕ} (hq : q.Prime)
    (he : 1 ≤ e) (P : G) (hP : addOrderOf P = q ^ e) :
    addOrderOf ((q ^ (e - 1)) • P) = q ∧
    (∀ m k : ℕ, m < e →
      (q ^ (e - 1 - m)) •
          (k • P - (qAdicPrefix q m k) • P) =
        (qAdicDigit q m k) • ((q ^ (e - 1)) • P)) ∧
    (∀ m k d : ℕ, d < q →
      d • ((q ^ (e - 1)) • P) =
          (qAdicDigit q m k) • ((q ^ (e - 1)) • P) →
        d = qAdicDigit q m k) ∧
    (∀ m k : ℕ,
      qAdicPrefix q (m + 1) k =
        qAdicPrefix q m k + qAdicDigit q m k * q ^ m) ∧
    (∀ k : ℕ, k % q ^ e = qAdicPrefix q e k) := by
  refine ⟨top_order hq he P hP, ?_, ?_, ?_, ?_⟩
  · intro m k hm
    exact lifting_residual hq he P hP m k hm
  · intro m k d hdq hd
    exact qAdicDigit_unique hq he P hP m k d hdq hd
  · intro m k
    exact qAdicPrefix_succ q m k hq.pos
  · intro k
    exact qAdicPrefix_e_eq_mod q e k

end ECDLP.R983
