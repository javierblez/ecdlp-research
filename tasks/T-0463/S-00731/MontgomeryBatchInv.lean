namespace MontgomeryBatchInv

/-- The 64-bit Montgomery radix `R = 2^64`. -/
def R : Nat := 2 ^ 64

/-- Low-limb Montgomery quotient `m = ((T mod R) * pInv) mod R`. -/
def redcM (pInv T : Nat) : Nat :=
  ((T % R) * pInv) % R

/-- Unreduced Montgomery quotient `(T + m * p) / R`. -/
def redcRaw (p pInv T : Nat) : Nat :=
  (T + redcM pInv T * p) / R

/-- Full Montgomery reduction `REDC(T)` with at most one conditional subtraction of `p`. -/
def redc (p pInv T : Nat) : Nat :=
  let t := redcRaw p pInv T
  if t ≥ p then t - p else t

/-- 64-bit Montgomery multiplication `montMul(a, b) = REDC(a * b)`. -/
def montMul (p pInv a b : Nat) : Nat :=
  redc p pInv (a * b)

theorem R_pos : 0 < R := by
  unfold R
  decide

theorem redcM_lt_R (pInv T : Nat) : redcM pInv T < R :=
  Nat.mod_lt _ R_pos

/-- Key divisibility lemma: when `p * pInv + 1 ≡ 0 (mod R)`, `R` divides `T + m * p`. -/
theorem redc_divisible (p pInv T : Nat) (hInv : (p * pInv + 1) % R = 0) :
    (T + redcM pInv T * p) % R = 0 := by
  unfold redcM
  have h1 : (T + ((T % R) * pInv % R) * p) % R =
      (T % R + (((T % R) * pInv) % R * p) % R) % R := Nat.add_mod _ _ _
  have h2 : (((T % R) * pInv) % R * p) % R = ((T % R) * (p * pInv)) % R := by
    rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
    have hassoc : (T % R) * pInv * p = (T % R) * (p * pInv) := by
      rw [Nat.mul_assoc, Nat.mul_comm pInv p]
    rw [hassoc]
  have h3 : (T % R + ((T % R) * (p * pInv)) % R) % R =
      (T % R + (T % R) * (p * pInv)) % R := by
    rw [Nat.add_mod (T % R) ((T % R) * (p * pInv)) R, Nat.mod_mod]
  have hfac : T % R + (T % R) * (p * pInv) = (T % R) * (p * pInv + 1) := by
    rw [Nat.mul_add, Nat.mul_one, Nat.add_comm]
  rw [h1, h2, h3, hfac, Nat.mul_mod, hInv, Nat.mul_zero, Nat.zero_mod]

/-- Exactness of `redcRaw`: `redcRaw(T) * R = T + m * p`. -/
theorem redcRaw_mul_R_eq (p pInv T : Nat) (hInv : (p * pInv + 1) % R = 0) :
    redcRaw p pInv T * R = T + redcM pInv T * p := by
  unfold redcRaw
  have hdiv := redc_divisible p pInv T hInv
  have hdm := Nat.div_add_mod (T + redcM pInv T * p) R
  rw [hdiv, Nat.add_zero, Nat.mul_comm] at hdm
  exact hdm

/-- Modular exactness of `redcRaw`: `(redcRaw(T) * R) % p = T % p`. -/
theorem redcRaw_mul_R_mod (p pInv T : Nat) (hInv : (p * pInv + 1) % R = 0) :
    (redcRaw p pInv T * R) % p = T % p := by
  rw [redcRaw_mul_R_eq p pInv T hInv]
  exact Nat.add_mul_mod_self_right T (redcM pInv T) p

/-- Strict `uint128` no-overflow theorem for `p < 2^63` (covers 48-bit `I-004` and 56-bit `I-005`). -/
theorem redc_no_overflow_u128 (p pInv T : Nat) (hp : p < 2 ^ 63) (hT : T < p * p) :
    T + redcM pInv T * p < 2 ^ 128 := by
  have hm : redcM pInv T < 2 ^ 64 := redcM_lt_R pInv T
  have hpp : p * p < 2 ^ 63 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_lt hp hp
  have hmp : redcM pInv T * p < 2 ^ 64 * 2 ^ 63 := Nat.mul_lt_mul_of_lt_of_lt hm hp
  omega

/-- Exact 1-bit carry bound for `p < 2^64` (covers 64-bit `I-006` where `2^63 <= p < 2^64`). -/
theorem redc_carry_bound_u129 (p pInv T : Nat) (hp : p < R) (hT : T < p * p) :
    T + redcM pInv T * p < 2 ^ 129 ∧ redcRaw p pInv T < 2 * p := by
  have hm : redcM pInv T < R := redcM_lt_R pInv T
  have hTRp : T < R * p := by
    have hle : p * p ≤ R * p := Nat.mul_le_mul_right p (Nat.le_of_lt hp)
    exact Nat.lt_of_lt_of_le hT hle
  have hmp : redcM pInv T * p < R * p := by
    rcases Nat.eq_zero_or_pos p with rfl | hpPos
    · simp at hT
    · exact Nat.mul_lt_mul_of_pos_right hm hpPos
  have hsum_lt_2Rp : T + redcM pInv T * p < 2 * p * R := by
    have h2 : R * p + R * p = 2 * p * R := by
      rw [← Nat.two_mul, Nat.mul_comm R p, Nat.mul_assoc]
    omega
  have hsum_u129 : T + redcM pInv T * p < 2 ^ 129 := by
    have h2pR : 2 * p * R < 2 * R * R := by
      have h1 : 2 * p < 2 * R := by omega
      exact Nat.mul_lt_mul_of_pos_right h1 R_pos
    have hRR : 2 * R * R = 2 ^ 129 := by
      unfold R; decide
    omega
  have hquot : redcRaw p pInv T < 2 * p := by
    unfold redcRaw
    exact (Nat.div_lt_iff_lt_mul R_pos).mpr hsum_lt_2Rp
  exact ⟨hsum_u129, hquot⟩

/-- Final range theorem: `REDC(T) < p` after at most one conditional subtraction. -/
theorem redc_lt (p pInv T : Nat) (hp : p < R) (hT : T < p * p) :
    redc p pInv T < p := by
  have hquot : redcRaw p pInv T < 2 * p := (redc_carry_bound_u129 p pInv T hp hT).2
  dsimp only [redc]
  split <;> omega

/-- Final congruence theorem: `(REDC(T) * 2^64) % p = T % p`. -/
theorem redc_congruence (p pInv T : Nat) (hInv : (p * pInv + 1) % R = 0) :
    (redc p pInv T * R) % p = T % p := by
  have hraw := redcRaw_mul_R_mod p pInv T hInv
  dsimp only [redc]
  split
  · rename_i hge
    have heq : (redcRaw p pInv T - p) * R + R * p = redcRaw p pInv T * R := by
      rw [Nat.mul_comm R p, ← Nat.add_mul, Nat.sub_add_cancel hge]
    have hmod : ((redcRaw p pInv T - p) * R) % p =
        ((redcRaw p pInv T - p) * R + R * p) % p :=
      (Nat.add_mul_mod_self_right _ R p).symm
    rw [hmod, heq]
    exact hraw
  · exact hraw

/-- Montgomery multiplication range: `a < p` and `b < p` imply `montMul p pInv a b < p`. -/
theorem montMul_lt (p pInv a b : Nat) (hp : p < R) (ha : a < p) (hb : b < p) :
    montMul p pInv a b < p :=
  redc_lt p pInv (a * b) hp (Nat.mul_lt_mul_of_lt_of_lt ha hb)

/-- Montgomery multiplication congruence: `(montMul p pInv a b * R) % p = (a * b) % p`. -/
theorem montMul_congruence (p pInv a b : Nat) (hInv : (p * pInv + 1) % R = 0) :
    (montMul p pInv a b * R) % p = (a * b) % p :=
  redc_congruence p pInv (a * b) hInv

/-- Cancellation of `R` modulo `p` derived directly from `(p * pInv + 1) % R = 0`. -/
theorem cancel_R_mod (p pInv u v : Nat) (hInv : (p * pInv + 1) % R = 0)
    (huv : (u * R) % p = (v * R) % p) :
    u % p = v % p := by
  let kR := (p * pInv + 1) / R
  have hKR : (kR * R) % p = 1 % p := by
    have hdm := Nat.div_add_mod (p * pInv + 1) R
    rw [hInv, Nat.add_zero, Nat.mul_comm] at hdm
    change ((p * pInv + 1) / R * R) % p = 1 % p
    rw [hdm, Nat.add_comm, Nat.add_mul_mod_self_left]
  have h1 : (kR * (u * R)) % p = (kR * (v * R)) % p := by
    rw [Nat.mul_mod kR (u * R) p, huv, ← Nat.mul_mod kR (v * R) p]
  have hu : (kR * (u * R)) % p = u % p := by
    have ha : kR * (u * R) = u * (kR * R) := by rw [Nat.mul_left_comm]
    rw [ha, Nat.mul_mod, hKR, ← Nat.mul_mod, Nat.mul_one]
  have hv : (kR * (v * R)) % p = v % p := by
    have ha : kR * (v * R) = v * (kR * R) := by rw [Nat.mul_left_comm]
    rw [ha, Nat.mul_mod, hKR, ← Nat.mul_mod, Nat.mul_one]
  rw [← hu, ← hv]
  exact h1

/-! Part 2: Arbitrary-length linear prefix-product Montgomery batch inversion -/

/-- Recursive linear prefix-product batch inversion over an arbitrary multiplication `mul`.
    Forward pass accumulates prefix products `acc`; backward pass returns `(invBefore, inverses)`.
    Works for any list length `n` (no power-of-two restriction). -/
def linearBatchInvGo (mul : Nat → Nat → Nat) (acc : Nat) : List Nat → Nat → Nat × List Nat
  | [], invAll => (invAll, [])
  | x :: xs, invAll =>
    let res := linearBatchInvGo mul (mul acc x) xs invAll
    (mul res.1 x, mul res.1 acc :: res.2)

/-- Top-level arbitrary-length linear batch inversion. -/
def linearBatchInv (mul : Nat → Nat → Nat) (one : Nat) (xs : List Nat) (invAll : Nat) : List Nat :=
  (linearBatchInvGo mul one xs invAll).2

/-- Modular product of a list starting from an accumulator. -/
def listProdMod (p acc : Nat) : List Nat → Nat
  | [] => acc % p
  | x :: xs => listProdMod p ((acc * x) % p) xs

theorem linearBatchInvGo_length (mul : Nat → Nat → Nat) (acc : Nat) (xs : List Nat) (invAll : Nat) :
    (linearBatchInvGo mul acc xs invAll).2.length = xs.length := by
  induction xs generalizing acc with
  | nil => rfl
  | cons x xs ih =>
    simp [linearBatchInvGo, ih]

theorem linearBatchInv_length (mul : Nat → Nat → Nat) (one : Nat) (xs : List Nat) (invAll : Nat) :
    (linearBatchInv mul one xs invAll).length = xs.length :=
  linearBatchInvGo_length mul one xs invAll

/-- Core invariant for standard modular multiplication `(a, b) => (a * b) % p`. -/
theorem linearBatchInvGo_mod_correct (p : Nat) (xs : List Nat) (acc invAll : Nat)
    (hInv : (invAll * listProdMod p acc xs) % p = 1 % p) :
    let res := linearBatchInvGo (fun a b => (a * b) % p) acc xs invAll
    (res.1 * acc) % p = 1 % p ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < res.2.length),
        (xs[i]'hx * res.2[i]'hy) % p = 1 % p := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨?_, ?_⟩
    · simpa [linearBatchInvGo, listProdMod, Nat.mul_mod] using hInv
    · intro i hx _
      cases hx
  | cons x xs ih =>
    have hInv' : (invAll * listProdMod p ((acc * x) % p) xs) % p = 1 % p := hInv
    obtain ⟨hAfter, hRest⟩ := ih ((acc * x) % p) hInv'
    let res := linearBatchInvGo (fun a b => (a * b) % p) ((acc * x) % p) xs invAll
    have hProd : (res.1 * (acc * x)) % p = 1 % p := by
      have htmp : (res.1 * ((acc * x) % p)) % p = (res.1 * (acc * x)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      rw [← htmp]
      exact hAfter
    refine ⟨?_, ?_⟩
    · show (((res.1 * x) % p) * acc) % p = 1 % p
      have h1 : (((res.1 * x) % p) * acc) % p = (res.1 * (acc * x)) % p := by
        rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        have hassoc : res.1 * x * acc = res.1 * (acc * x) := by
          rw [Nat.mul_assoc, Nat.mul_comm x acc]
        rw [hassoc]
      rw [h1]
      exact hProd
    · intro i hx hy
      cases i with
      | zero =>
        show (x * ((res.1 * acc) % p)) % p = 1 % p
        have h1 : (x * ((res.1 * acc) % p)) % p = (res.1 * (acc * x)) % p := by
          rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
          have hassoc : x * (res.1 * acc) = res.1 * (acc * x) := by
            rw [Nat.mul_comm x (res.1 * acc), Nat.mul_assoc]
          rw [hassoc]
        rw [h1]
        exact hProd
      | succ j =>
        exact hRest j (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- Arbitrary-length batch inversion correctness under modular multiplication. -/
theorem linearBatchInv_mod_correct (p : Nat) (xs : List Nat) (invAll : Nat)
    (hp : 1 < p) (hInv : (invAll * listProdMod p 1 xs) % p = 1) :
    let ys := linearBatchInv (fun a b => (a * b) % p) 1 xs invAll
    ys.length = xs.length ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
        (xs[i]'hx * ys[i]'hy) % p = 1 := by
  have h1mod : 1 % p = 1 := Nat.mod_eq_of_lt hp
  have hInv' : (invAll * listProdMod p 1 xs) % p = 1 % p := by rw [h1mod]; exact hInv
  have hlen := linearBatchInv_length (fun a b => (a * b) % p) 1 xs invAll
  have hcorr := (linearBatchInvGo_mod_correct p xs 1 invAll hInv').2
  refine ⟨hlen, ?_⟩
  intro i hx hy
  have hi := hcorr i hx hy
  rw [h1mod] at hi
  exact hi

/-- Zero-element exclusion: if any entry in `xs` is `0 mod p`, the accumulated product is `0 mod p`. -/
theorem listProdMod_zero_of_zero_acc (p : Nat) (xs : List Nat) :
    listProdMod p 0 xs = 0 := by
  induction xs with
  | nil => simp [listProdMod]
  | cons x xs ih =>
    simp [listProdMod, ih]

theorem listProdMod_eq_zero_of_mem_zero (p acc : Nat) (xs : List Nat)
    (h0 : ∃ x ∈ xs, x % p = 0) :
    listProdMod p acc xs = 0 := by
  induction xs generalizing acc with
  | nil =>
    rcases h0 with ⟨x, hmem, _⟩
    cases hmem
  | cons x xs ih =>
    rcases h0 with ⟨z, hmem, hz⟩
    cases hmem with
    | head =>
      have hax : (acc * x) % p = 0 := by
        rw [Nat.mul_mod, hz, Nat.mul_zero, Nat.zero_mod]
      simp [listProdMod, hax, listProdMod_zero_of_zero_acc]
    | tail _ htail =>
      exact ih ((acc * x) % p) ⟨z, htail, hz⟩

theorem zero_element_excluded (p : Nat) (xs : List Nat) (invAll : Nat)
    (h0 : ∃ x ∈ xs, x % p = 0) :
    (invAll * listProdMod p 1 xs) % p ≠ 1 := by
  rw [listProdMod_eq_zero_of_mem_zero p 1 xs h0, Nat.mul_zero, Nat.zero_mod]
  omega

/-! Part 3: Composition with 64-bit Montgomery multiplication (`montMul`) -/

/-- Forward prefix product using `montMul p pInv`. -/
def listProdMont (p pInv acc : Nat) : List Nat → Nat
  | [] => acc
  | x :: xs => listProdMont p pInv (montMul p pInv acc x) xs

/-- `listProdMont` preserves reducedness `< p`. -/
theorem listProdMont_lt (p pInv acc : Nat) (xs : List Nat)
    (hp : p < R) (hacc : acc < p) (hxs : ∀ x ∈ xs, x < p) :
    listProdMont p pInv acc xs < p := by
  induction xs generalizing acc with
  | nil => exact hacc
  | cons x xs ih =>
    have hx : x < p := hxs x (List.Mem.head xs)
    have hrest : ∀ y ∈ xs, y < p := fun y hy => hxs y (List.Mem.tail x hy)
    exact ih (montMul p pInv acc x) (montMul_lt p pInv acc x hp hacc hx) hrest

/-- Core Montgomery batch-inversion invariant for arbitrary list length. -/
theorem linearBatchInvGo_mont_correct (p pInv : Nat) (xs : List Nat) (acc invAll : Nat)
    (hp : p < R) (hInvR : (p * pInv + 1) % R = 0)
    (hacc : acc < p) (hinvLt : invAll < p) (hxs : ∀ x ∈ xs, x < p)
    (hRoot : (invAll * listProdMont p pInv acc xs) % p = (R * R) % p) :
    let res := linearBatchInvGo (montMul p pInv) acc xs invAll
    res.1 < p ∧
      (res.1 * acc) % p = (R * R) % p ∧
      (∀ y ∈ res.2, y < p) ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < res.2.length),
        (xs[i]'hx * res.2[i]'hy) % p = (R * R) % p := by
  induction xs generalizing acc with
  | nil =>
    refine ⟨hinvLt, hRoot, ?_, ?_⟩
    · intro y hy; cases hy
    · intro i hx _; cases hx
  | cons x xs ih =>
    have hxLt : x < p := hxs x (List.Mem.head xs)
    have hrestLt : ∀ z ∈ xs, z < p := fun z hz => hxs z (List.Mem.tail x hz)
    have hacc' : montMul p pInv acc x < p := montMul_lt p pInv acc x hp hacc hxLt
    obtain ⟨hRes1Lt, hAfter, hYsLt, hRest⟩ := ih (montMul p pInv acc x) hacc' hrestLt hRoot
    let res := linearBatchInvGo (montMul p pInv) (montMul p pInv acc x) xs invAll
    have hMulCong : (montMul p pInv acc x * R) % p = (acc * x) % p :=
      montMul_congruence p pInv acc x hInvR
    have hKey : (res.1 * (acc * x)) % p = (R * R * R) % p := by
      have h1 : (res.1 * (montMul p pInv acc x * R)) % p =
          ((res.1 * montMul p pInv acc x) * R) % p := by
        rw [Nat.mul_assoc]
      have h2 : ((res.1 * montMul p pInv acc x) * R) % p = (R * R * R) % p := by
        rw [Nat.mul_mod, hAfter, ← Nat.mul_mod]
      have h3 : (res.1 * (montMul p pInv acc x * R)) % p = (res.1 * (acc * x)) % p := by
        rw [Nat.mul_mod, hMulCong, ← Nat.mul_mod]
      rw [← h3, h1, h2]
    have hNextInvLt : montMul p pInv res.1 x < p := montMul_lt p pInv res.1 x hp hRes1Lt hxLt
    have hOutLt : montMul p pInv res.1 acc < p := montMul_lt p pInv res.1 acc hp hRes1Lt hacc
    have hNextInvEq : (montMul p pInv res.1 x * acc) % p = (R * R) % p := by
      apply cancel_R_mod p pInv _ _ hInvR
      have h1 : (montMul p pInv res.1 x * acc * R) % p =
          (montMul p pInv res.1 x * R * acc) % p := by
        rw [Nat.mul_right_comm]
      rw [h1, Nat.mul_mod, montMul_congruence p pInv res.1 x hInvR, ← Nat.mul_mod]
      have ha : res.1 * x * acc = res.1 * (acc * x) := by
        rw [Nat.mul_assoc, Nat.mul_comm x acc]
      rw [ha]
      exact hKey
    have hHeadEq : (x * montMul p pInv res.1 acc) % p = (R * R) % p := by
      apply cancel_R_mod p pInv _ _ hInvR
      have h1 : (x * montMul p pInv res.1 acc * R) % p =
          (x * (montMul p pInv res.1 acc * R)) % p := by
        rw [Nat.mul_assoc]
      rw [h1, Nat.mul_mod, montMul_congruence p pInv res.1 acc hInvR, ← Nat.mul_mod]
      have ha : x * (res.1 * acc) = res.1 * (acc * x) := by
        rw [Nat.mul_comm x (res.1 * acc), Nat.mul_assoc]
      rw [ha]
      exact hKey
    refine ⟨hNextInvLt, hNextInvEq, ?_, ?_⟩
    · intro y hy
      cases hy with
      | head => exact hOutLt
      | tail _ htail => exact hYsLt y htail
    · intro i hx hy
      cases i with
      | zero => exact hHeadEq
      | succ j => exact hRest j (Nat.lt_of_succ_lt_succ hx) (Nat.lt_of_succ_lt_succ hy)

/-- Top-level Montgomery-composed arbitrary-length batch inversion theorem:
    Every output `y_i` is reduced (`< p`) and satisfies both `(x_i * y_i) % p = (R * R) % p`
    and `montMul p pInv x_i y_i = R % p` (the exact Montgomery representation of `1`). -/
theorem linearBatchInv_mont_correct (p pInv : Nat) (xs : List Nat) (invAll : Nat)
    (hp0 : 0 < p) (hp : p < R) (hInvR : (p * pInv + 1) % R = 0)
    (hinvLt : invAll < p) (hxs : ∀ x ∈ xs, x < p)
    (hRoot : (invAll * listProdMont p pInv (R % p) xs) % p = (R * R) % p) :
    let ys := linearBatchInv (montMul p pInv) (R % p) xs invAll
    ys.length = xs.length ∧
      (∀ y ∈ ys, y < p) ∧
      ∀ (i : Nat) (hx : i < xs.length) (hy : i < ys.length),
        (xs[i]'hx * ys[i]'hy) % p = (R * R) % p ∧
          montMul p pInv (xs[i]'hx) (ys[i]'hy) = R % p := by
  have hRmodLt : R % p < p := Nat.mod_lt R hp0
  have hlen := linearBatchInv_length (montMul p pInv) (R % p) xs invAll
  obtain ⟨_, _, hYsLt, hPairs⟩ :=
    linearBatchInvGo_mont_correct p pInv xs (R % p) invAll hp hInvR hRmodLt hinvLt hxs hRoot
  refine ⟨hlen, hYsLt, ?_⟩
  intro i hx hy
  have hxy := hPairs i hx hy
  refine ⟨hxy, ?_⟩
  have hxiLt : xs[i]'hx < p := hxs (xs[i]'hx) (List.getElem_mem hx)
  have hyiLt : (linearBatchInv (montMul p pInv) (R % p) xs invAll)[i]'hy < p :=
    hYsLt _ (List.getElem_mem hy)
  have hmlt : montMul p pInv (xs[i]'hx) ((linearBatchInv (montMul p pInv) (R % p) xs invAll)[i]'hy) < p :=
    montMul_lt p pInv _ _ hp hxiLt hyiLt
  have hcong : (montMul p pInv (xs[i]'hx) ((linearBatchInv (montMul p pInv) (R % p) xs invAll)[i]'hy) * R) % p =
      (R * R) % p := by
    rw [montMul_congruence p pInv _ _ hInvR]
    exact hxy
  have hmodEq : montMul p pInv (xs[i]'hx) ((linearBatchInv (montMul p pInv) (R % p) xs invAll)[i]'hy) % p = R % p :=
    cancel_R_mod p pInv _ R hInvR hcong
  rw [Nat.mod_eq_of_lt hmlt] at hmodEq
  exact hmodEq

end MontgomeryBatchInv
