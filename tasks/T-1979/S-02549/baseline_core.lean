import Mathlib
open Finset
def fall (N:ℕ):ℕ → ℕ
  | 0=>1
  | k+1=>fall N k*(N-k)
theorem fall_succ (N k:ℕ):fall N (k+1)=fall N k*(N-k):=rfl
theorem fall_zero_lt (N k:ℕ) (h:N < k):fall N k=0:=by
  induction k with
  | zero=>omega
  | succ k ih=>
      rw [fall_succ]
      by_cases hk:N < k
      · rw [ih hk,Nat.zero_mul]
      · have:k=N:=by omega
        subst this
        simp
noncomputable def surv (N k:ℕ):ℝ:=
  (fall N k:ℝ)/(N:ℝ)^k
theorem surv_zero (N:ℕ):surv N 0=1:=by simp [surv,fall]
theorem surv_nonneg (N k:ℕ):0 ≤ surv N k:=
  div_nonneg (by positivity) (by positivity)
theorem surv_succ (N k:ℕ) (hN:0 < N) (hk:k ≤ N):
    surv N (k+1)=surv N k*(1-(k:ℝ)/(N:ℝ)):=by
  have hNr:(N:ℝ) ≠ 0:=by exact_mod_cast Nat.ne_of_gt hN
  simp only [surv,fall_succ,Nat.cast_mul,Nat.cast_sub hk,pow_succ]
  field_simp [hNr]
theorem surv_top (N:ℕ):surv N (N+1)=0:=by
  have h0:fall N (N+1)=0:=by rw [fall_succ]; simp
  simp [surv,h0]
theorem surv_le_exp (N k:ℕ) (hN:0 < N):
    surv N k ≤ Real.exp (-((k:ℝ)*((k:ℝ)-1))/(2*(N:ℝ))):=by
  have hNpos:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
  induction k with
  | zero=>simp [surv,fall]
  | succ k ih=>
      by_cases hk:k+1 ≤ N
      · have hkN:k ≤ N:=by omega
        rw [surv_succ N k hN hkN]
        have h1:0 ≤ 1-(k:ℝ)/(N:ℝ):=by
          have:(k:ℝ)/(N:ℝ) ≤ 1:=by
            rw [div_le_one hNpos]
            exact_mod_cast hkN
          linarith
        have h2:1-(k:ℝ)/(N:ℝ) ≤ Real.exp (-((k:ℝ)/(N:ℝ))):=by
          have h:=Real.add_one_le_exp (-((k:ℝ)/(N:ℝ)))
          linarith only [h]
        have h3:=mul_le_mul ih h2 h1 (Real.exp_pos _).le
        refine le_trans h3 ?_
        rw [← Real.exp_add]
        have he:-((k:ℝ)*((k:ℝ)-1))/(2*(N:ℝ))+-((k:ℝ)/(N:ℝ))=
            -(((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)-1))/(2*(N:ℝ)):=by
          push_cast
          field_simp [ne_of_gt hNpos]
          ring
        rw [he]
      · have hz:fall N (k+1)=0:=fall_zero_lt N (k+1) (by omega)
        rw [surv,hz]
        simp only [Nat.cast_zero,zero_div]
        exact (Real.exp_pos _).le
theorem surv_ge (N k:ℕ) (hN:0 < N) (hk:k ≤ N):
    1-((k:ℝ)*((k:ℝ)-1))/(2*(N:ℝ)) ≤ surv N k:=by
  have hNpos:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
  induction k with
  | zero=>simp [surv,fall]
  | succ k ih=>
      have hkN:k ≤ N:=by omega
      rw [surv_succ N k hN hkN]
      have hfac:0 ≤ 1-(k:ℝ)/(N:ℝ):=by
        have:(k:ℝ)/(N:ℝ) ≤ 1:=by
          rw [div_le_one hNpos]; exact_mod_cast hkN
        linarith
      refine le_trans ?_ (mul_le_mul_of_nonneg_right (ih hkN) hfac)
      have hT:0 ≤ ((k:ℝ)*((k:ℝ)-1))/(2*(N:ℝ)):=by
        rcases Nat.eq_zero_or_pos k with h0 | hpos
        · subst h0; simp
        · have hk1:(1:ℝ) ≤ (k:ℝ):=by exact_mod_cast hpos
          have hk0:(0:ℝ) ≤ (k:ℝ):=by linarith
          have hk2:(0:ℝ) ≤ (k:ℝ)-1:=by linarith
          exact div_nonneg (mul_nonneg hk0 hk2) (by positivity)
      have hx:0 ≤ (k:ℝ)/(N:ℝ):=by positivity
      have hid:(((k+1:ℕ):ℝ)*(((k+1:ℕ):ℝ)-1))/(2*(N:ℝ))=
          ((k:ℝ)*((k:ℝ)-1))/(2*(N:ℝ))+(k:ℝ)/(N:ℝ):=by
        push_cast
        field_simp
        ring
      have hprod:0 ≤ (((k:ℝ)*((k:ℝ)-1))/(2*(N:ℝ)))*((k:ℝ)/(N:ℝ)):=
        mul_nonneg hT hx
      rw [hid]
      nlinarith
noncomputable def expFirst (N:ℕ):ℝ:=
  ∑ k ∈ Finset.range (N+1),surv N k
noncomputable def mass (N t:ℕ):ℝ:=surv N (t-1)-surv N t
theorem exp_neg_quad_le_one (N k:ℕ) (hN:0 < N):
    Real.exp (-((k:ℝ)*((k:ℝ)-1))/(2*(N:ℝ))) ≤ 1:=by
  have hNpos:(0:ℝ) < (N:ℝ):=by exact_mod_cast hN
  have hq:0 ≤ (k:ℝ)*((k:ℝ)-1):=by
    rcases Nat.eq_zero_or_pos k with h0 | hpos
    · subst h0; simp
    · have hk1:(1:ℝ) ≤ (k:ℝ):=by exact_mod_cast hpos
      nlinarith
  exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by linarith) (by positivity))
theorem geom_sum_le_inv_one_sub (r:ℝ) (M:ℕ) (hr0:0 ≤ r) (hr1:r < 1):
    (∑ j ∈ Finset.range M,r^j) ≤ 1/(1-r):=by
  have hd:0 < 1-r:=by linarith
  have htel:(1-r)*(∑ j ∈ Finset.range M,r^j)=1-r^M:=by
    induction M with
    | zero=>simp
    | succ M ih=>
        rw [Finset.sum_range_succ,mul_add,ih,pow_succ]
        ring
  have hle:(1-r)*(∑ j ∈ Finset.range M,r^j) ≤ 1:=by
    rw [htel]
    have:=pow_nonneg hr0 M
    linarith
  calc
    (∑ j ∈ Finset.range M,r^j)=((1-r)*(∑ j ∈ Finset.range M,r^j))/(1-r):=by
      field_simp [ne_of_gt hd]
    _ ≤ 1/(1-r):=div_le_div_of_nonneg_right hle hd.le
theorem inv_one_sub_exp_neg_le (a:ℝ) (ha:0 < a):
    1/(1-Real.exp (-a)) ≤ 1+1/a:=by
  have hep:0 < Real.exp a:=Real.exp_pos a
  have hge:1+a ≤ Real.exp a:=by linarith [Real.add_one_le_exp a]
  have hneg:Real.exp (-a)=(Real.exp a)⁻¹:=Real.exp_neg a
  have hd:0 < 1-Real.exp (-a):=by
    rw [hneg]
    have:(Real.exp a)⁻¹ < 1:=inv_lt_one_of_one_lt₀ (by linarith)
    linarith
  have hprod:(1+a)*Real.exp (-a) ≤ 1:=by
    rw [hneg]
    have h1:(1+a)*(Real.exp a)⁻¹=(1+a)/Real.exp a:=by ring
    rw [h1]
    exact (div_le_one hep).mpr hge
  have hkey:a ≤ (1+a)*(1-Real.exp (-a)):=by nlinarith
  have hdiv:1/(1-Real.exp (-a)) ≤ (1+a)/a:=by
    rw [div_le_iff₀ hd]
    have hm:((1+a)/a)*(1-Real.exp (-a))=((1+a)*(1-Real.exp (-a)))/a:=by
      rw [div_mul_eq_mul_div]
    rw [hm,le_div_iff₀ ha]
    linarith
  have hr:(1+a)/a=1+1/a:=by field_simp [ne_of_gt ha]; ring
  rwa [hr] at hdiv
theorem split_sqrt (N:ℕ):
    (∑ k ∈ Finset.range (N+1),surv N k)=
      (∑ k ∈ Finset.range (Nat.sqrt N+1),surv N k)+
        (∑ j ∈ Finset.range (N-Nat.sqrt N),surv N (Nat.sqrt N+1+j)):=by
  have hsp:N+1=(Nat.sqrt N+1)+(N-Nat.sqrt N):=by
    have:=Nat.sqrt_le_self N
    omega
  rw [hsp,Finset.sum_range_add]
theorem sqrt_bounds (N:ℕ) (hN:1 ≤ N):
    Real.sqrt (N:ℝ) ≤ (Nat.sqrt N:ℝ)+1 ∧ (Nat.sqrt N:ℝ) ≤ Real.sqrt (N:ℝ):=by
  have hNpos:(0:ℝ) < (N:ℝ):=by exact_mod_cast (by omega:0 < N)
  have hsqn:(Real.sqrt (N:ℝ))^2=(N:ℝ):=Real.sq_sqrt hNpos.le
  have h1:(N:ℝ) ≤ ((Nat.sqrt N:ℝ)+1)^2:=by
    have h:=Nat.lt_succ_sqrt' N
    have hc:(N:ℝ) < ((Nat.sqrt N+1:ℕ):ℝ)^2:=by exact_mod_cast h
    push_cast at hc
    linarith
  have h2:((Nat.sqrt N:ℝ))^2 ≤ (N:ℝ):=by exact_mod_cast Nat.sqrt_le' N
  have h0:(0:ℝ) ≤ (Nat.sqrt N:ℝ):=by positivity
  constructor
  · calc
      Real.sqrt (N:ℝ) ≤ Real.sqrt (((Nat.sqrt N:ℝ)+1)^2):=Real.sqrt_le_sqrt h1
      _=(Nat.sqrt N:ℝ)+1:=by rw [Real.sqrt_sq (by positivity)]
  · nlinarith [Real.sqrt_nonneg (N:ℝ)]
theorem expected_first_repeat_ge_sqrt (N:ℕ) (hN:1 ≤ N):
    Real.sqrt (N:ℝ)/2 ≤ expFirst N:=by
  set m:ℕ:=Nat.sqrt N with hm
  have hNpos:0 < N:=by omega
  have hmN:m ≤ N:=Nat.sqrt_le_self N
  have hsq:m^2 ≤ N:=Nat.sqrt_le' N
  have hfirst:((m:ℝ)+1)/2 ≤ ∑ k ∈ Finset.range (m+1),surv N k:=by
    have hterm:∀ k ∈ Finset.range (m+1),(1/2:ℝ) ≤ surv N k:=by
      intro k hk
      have hkm:k ≤ m:=Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      have hkN:k ≤ N:=le_trans hkm hmN
      have hlow:=surv_ge N k hNpos hkN
      have hkr:(k:ℝ)*((k:ℝ)-1) ≤ (N:ℝ):=by
        have hkR:(k:ℝ) ≤ (m:ℝ):=by exact_mod_cast hkm
        have hkk:(k:ℝ)*(k:ℝ) ≤ (m:ℝ)*(m:ℝ):=
          mul_le_mul hkR hkR (by positivity) (by positivity)
        have hmR:(m:ℝ)^2 ≤ (N:ℝ):=by exact_mod_cast hsq
        have hk0:(0:ℝ) ≤ (k:ℝ):=by positivity
        nlinarith
      have hcoef:((k:ℝ)*((k:ℝ)-1))/(2*(N:ℝ)) ≤ 1/2:=by
        rw [div_le_iff₀ (by positivity:(0:ℝ) < 2*(N:ℝ))]
        nlinarith
      linarith
    calc
      ((m:ℝ)+1)/2=∑ k ∈ Finset.range (m+1),(1/2:ℝ):=by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        push_cast
        ring
      _ ≤ ∑ k ∈ Finset.range (m+1),surv N k:=Finset.sum_le_sum hterm
  have hsp:=split_sqrt N
  rw [← hm] at hsp
  unfold expFirst
  rw [hsp]
  have htn:0 ≤ ∑ j ∈ Finset.range (N-m),surv N (m+1+j):=by
    exact Finset.sum_nonneg (fun j hj=>surv_nonneg N (m+1+j))
  have hs:=(sqrt_bounds N hN).1
  have hge:((m:ℝ)+1)/2 ≤
      (∑ k ∈ Finset.range (m+1),surv N k)+∑ j ∈ Finset.range (N-m),surv N (m+1+j):=by
    linarith
  linarith [hfirst,hs]
theorem expected_first_repeat_le_sqrt (N:ℕ) (hN:1 ≤ N):
    expFirst N ≤ 2*Real.sqrt (N:ℝ)+2:=by
  set m:ℕ:=Nat.sqrt N with hm
  have hNpos:0 < N:=by omega
  have hNposr:(0:ℝ) < (N:ℝ):=by exact_mod_cast hNpos
  have hNr:(N:ℝ) ≠ 0:=ne_of_gt hNposr
  have sb:=sqrt_bounds N hN
  have hhead:(∑ k ∈ Finset.range (m+1),surv N k) ≤ Real.sqrt (N:ℝ)+1:=by
    have hterm:∀ k ∈ Finset.range (m+1),surv N k ≤ (1:ℝ):=by
      intro k hk
      exact le_trans (surv_le_exp N k hNpos) (exp_neg_quad_le_one N k hNpos)
    calc
      (∑ k ∈ Finset.range (m+1),surv N k) ≤ ∑ k ∈ Finset.range (m+1),(1:ℝ):=
        Finset.sum_le_sum hterm
      _=(m:ℝ)+1:=by
        rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul]
        push_cast
        ring
      _ ≤ Real.sqrt (N:ℝ)+1:=by linarith [sb.2]
  have htail:(∑ j ∈ Finset.range (N-m),surv N (m+1+j)) ≤ Real.sqrt (N:ℝ)+1:=by
    set a:ℝ:=((m:ℝ)+1)/(N:ℝ) with ha
    have ha0:0 < a:=by rw [ha]; positivity
    set r:ℝ:=Real.exp (-a) with hr
    have hr0:0 ≤ r:=(Real.exp_pos _).le
    have hr1:r < 1:=by rw [hr]; exact Real.exp_lt_one_iff.mpr (by linarith)
    have hbase:surv N (m+1) ≤ 1:=
      le_trans (surv_le_exp N (m+1) hNpos) (exp_neg_quad_le_one N (m+1) hNpos)
    have hstep:∀ j:ℕ,m+1+j ≤ N → surv N (m+1+j) ≤ r^j:=by
      intro j
      induction j with
      | zero=>intro _; simpa using hbase
      | succ j ih=>
          intro hjN
          have hjle:m+1+j ≤ N:=by omega
          have hsucc:=surv_succ N (m+1+j) hNpos hjle
          have hidx:m+1+(j+1)=(m+1+j)+1:=by omega
          have h1:0 ≤ 1-((m+1+j:ℕ):ℝ)/(N:ℝ):=by
            have hc:((m+1+j:ℕ):ℝ) ≤ (N:ℝ):=by exact_mod_cast hjle
            rw [sub_nonneg,div_le_one hNposr]
            exact hc
          have h2:1-((m+1+j:ℕ):ℝ)/(N:ℝ) ≤ r:=by
            have hge:a ≤ ((m+1+j:ℕ):ℝ)/(N:ℝ):=by
              rw [ha]
              exact div_le_div_of_nonneg_right (by push_cast; linarith) hNposr.le
            have h3:1-((m+1+j:ℕ):ℝ)/(N:ℝ) ≤
                Real.exp (-(((m+1+j:ℕ):ℝ)/(N:ℝ))):=by
              have h:=Real.add_one_le_exp (-(((m+1+j:ℕ):ℝ)/(N:ℝ)))
              linarith only [h]
            exact le_trans h3 (Real.exp_le_exp.mpr (neg_le_neg hge))
          have hmul:=mul_le_mul (ih hjle) h2 h1 (pow_nonneg hr0 j)
          rw [hidx,hsucc]
          refine le_trans hmul ?_
          rw [pow_succ]
    have hgeom:(∑ j ∈ Finset.range (N-m),surv N (m+1+j)) ≤
        ∑ j ∈ Finset.range (N-m),r^j:=by
      exact Finset.sum_le_sum (fun j hj=>hstep j (by have:=Finset.mem_range.mp hj; omega))
    have h1:=hgeom.trans (geom_sum_le_inv_one_sub r (N-m) hr0 hr1)
    have h2:1/(1-r) ≤ 1+1/a:=by simpa [r] using inv_one_sub_exp_neg_le a ha0
    have h3:1/a=(N:ℝ)/((m:ℝ)+1):=by
      rw [ha]; field_simp [ne_of_gt ha0,(by positivity:(m:ℝ)+1 ≠ 0)]
    have h4:(N:ℝ)/((m:ℝ)+1) ≤ Real.sqrt (N:ℝ):=by
      rw [div_le_iff₀ (by positivity:(0:ℝ) < (m:ℝ)+1)]
      have hmul:Real.sqrt (N:ℝ)*Real.sqrt (N:ℝ) ≤ ((m:ℝ)+1)*Real.sqrt (N:ℝ):=
        mul_le_mul_of_nonneg_right sb.1 (Real.sqrt_nonneg _)
      have hsq:(Real.sqrt (N:ℝ))^2=(N:ℝ):=Real.sq_sqrt hNposr.le
      linarith
    calc
      (∑ j ∈ Finset.range (N-m),surv N (m+1+j)) ≤ 1/(1-r):=h1
      _ ≤ 1+1/a:=h2
      _=1+(N:ℝ)/((m:ℝ)+1):=by rw [h3]
      _ ≤ Real.sqrt (N:ℝ)+1:=by linarith [h4]
  have hsp:=split_sqrt N
  rw [← hm] at hsp
  unfold expFirst
  rw [hsp]
  linarith [hhead,htail]
theorem expected_first_repeat_birthday_bounds (N:ℕ) (hN:1 ≤ N):
    (1/4:ℝ)*Real.sqrt (Real.pi*(N:ℝ)/2) ≤ expFirst N ∧
      expFirst N ≤ 3+2*Real.sqrt (Real.pi*(N:ℝ)/2):=by
  have hN0:(0:ℝ) ≤ (N:ℝ):=by positivity
  have hlow:=expected_first_repeat_ge_sqrt N hN
  have hhigh:=expected_first_repeat_le_sqrt N hN
  have hsc:Real.sqrt (Real.pi*(N:ℝ)/2) ≤ 2*Real.sqrt (N:ℝ):=by
    have hi:Real.pi*(N:ℝ)/2 ≤ (2*Real.sqrt (N:ℝ))^2:=by
      have hsq:(Real.sqrt (N:ℝ))^2=(N:ℝ):=Real.sq_sqrt hN0
      nlinarith [Real.pi_lt_four]
    calc
      Real.sqrt (Real.pi*(N:ℝ)/2) ≤ Real.sqrt ((2*Real.sqrt (N:ℝ))^2):=
        Real.sqrt_le_sqrt hi
      _=2*Real.sqrt (N:ℝ):=by rw [Real.sqrt_sq (by positivity)]
  have hsh:Real.sqrt (N:ℝ) ≤ Real.sqrt (Real.pi*(N:ℝ)/2):=by
    apply Real.sqrt_le_sqrt
    nlinarith [Real.pi_gt_three]
  constructor<;>nlinarith
theorem weighted_decay_sum (p:ℕ → ℝ) (M:ℕ) (s:ℝ) (hp:p M=0):
    (∑ t ∈ Finset.range (M+1),(p (t-1)-p t)*s^t)=
      p 0-(1-s)*(∑ k ∈ Finset.range M,p k*s^k):=by
  have h1:(∑ t ∈ Finset.range (M+1),p (t-1)*s^t)=
      p 0+s*(∑ k ∈ Finset.range M,p k*s^k):=by
    rw [Finset.sum_range_succ',Finset.mul_sum,add_comm]
    simp only [Nat.zero_sub,pow_zero,mul_one]
    congr 1
    exact Finset.sum_congr rfl (fun k hk=>by rw [Nat.add_sub_cancel,pow_succ]; ring)
  have h2:(∑ t ∈ Finset.range (M+1),p t*s^t)=
      ∑ k ∈ Finset.range M,p k*s^k:=by
    rw [Finset.sum_range_succ,hp,zero_mul,add_zero]
  calc
    (∑ t ∈ Finset.range (M+1),(p (t-1)-p t)*s^t)
        =(∑ t ∈ Finset.range (M+1),p (t-1)*s^t) -
            (∑ t ∈ Finset.range (M+1),p t*s^t):=by
          rw [← Finset.sum_sub_distrib]
          exact Finset.sum_congr rfl (fun t ht=>by ring)
    _=p 0-(1-s)*(∑ k ∈ Finset.range M,p k*s^k):=by
          rw [h1,h2]; ring
noncomputable def geomSurv (q:ℝ) (k:ℕ):ℝ:=(1-q)^k
noncomputable def absorbMass (q:ℝ) (k:ℕ):ℝ:=(1-q)^k*q
theorem geom_survival_law (q:ℝ) (n:ℕ):
    (∑ k ∈ Finset.range n,absorbMass q k)=1-geomSurv q n:=by
  induction n with
  | zero=>simp [absorbMass,geomSurv]
  | succ n ih=>
      rw [Finset.sum_range_succ,ih]
      simp only [absorbMass,geomSurv,pow_succ]
      ring
theorem repeat_before_absorb_formula (N:ℕ) (q:ℝ):
    (∑ t ∈ Finset.range (N+2),mass N t*(1-q)^t)=
      1-q*(∑ k ∈ Finset.range (N+1),surv N k*(1-q)^k):=by
  have h:=weighted_decay_sum (fun k=>surv N k) (N+1) (1-q) (surv_top N)
  have h0:surv N 0=1:=surv_zero N
  have hN2:N+1+1=N+2:=by omega
  rw [hN2] at h
  have hsub:1-(1-q)=q:=by ring
  rw [hsub,h0] at h
  simpa [mass] using h
theorem burnside_orbit_count (G X:Type*) [Group G] [Fintype G] [MulAction G X]
    [Fintype X] [DecidableEq X] [Fintype (Quotient (MulAction.orbitRel G X))]:
    (∑ g:G,Fintype.card (MulAction.fixedBy X g))=
      Fintype.card (Quotient (MulAction.orbitRel G X))*Fintype.card G:=
  MulAction.sum_card_fixedBy_eq_card_orbits_mul_card_group G X
theorem fold_orbit_count_bounds (G X:Type*) [Group G] [Fintype G] [DecidableEq G] [MulAction G X]
    [Fintype X] [DecidableEq X] [Fintype (Quotient (MulAction.orbitRel G X))]
    (F:ℕ) (hF:∀ g:G,g ≠ 1 → Fintype.card (MulAction.fixedBy X g) ≤ F):
    Fintype.card X ≤ Fintype.card (Quotient (MulAction.orbitRel G X))*Fintype.card G ∧
      Fintype.card (Quotient (MulAction.orbitRel G X))*Fintype.card G ≤
        Fintype.card X+(Fintype.card G-1)*F:=by
  have hB:=burnside_orbit_count G X
  have hfix1:Fintype.card (MulAction.fixedBy X (1:G))=Fintype.card X:=by
    simp [MulAction.fixedBy]
  constructor
  · have hle:=Finset.single_le_sum (f:=fun g=>Fintype.card (MulAction.fixedBy X g))
      (fun g _=>Nat.zero_le _) (Finset.mem_univ (1:G))
    rw [hfix1,hB] at hle
    exact hle
  · have hsum:(∑ g ∈ Finset.univ.erase (1:G),Fintype.card (MulAction.fixedBy X g)) ≤
        (Fintype.card G-1)*F:=by
      calc
        _ ≤ ∑ g ∈ Finset.univ.erase (1:G),F:=
          Finset.sum_le_sum (fun g hg=>hF g (Finset.ne_of_mem_erase hg))
        _=_:=by simp [Finset.sum_const,Finset.card_erase_of_mem,Finset.card_univ]
    have hsplit:=Finset.add_sum_erase (Finset.univ:Finset G)
      (fun g=>Fintype.card (MulAction.fixedBy X g)) (Finset.mem_univ (1:G))
    rw [hfix1] at hsplit
    calc
      Fintype.card (Quotient (MulAction.orbitRel G X))*Fintype.card G
          =Fintype.card X+(∑ g ∈ Finset.univ.erase (1:G),Fintype.card (MulAction.fixedBy X g)):=by
            rw [← hB,← hsplit]
      _ ≤ Fintype.card X+(Fintype.card G-1)*F:=Nat.add_le_add_left hsum _
