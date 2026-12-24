import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.BinomialTail
import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorPolynomials

/-! Bounds on the literal original detector polynomial and its continuation
after division by the exact factor X. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.ActualTraceReview

open Set Finset Polynomial Real

theorem detectorPolynomial_eval_binomial (a theta : ℝ) (Q : ℕ) (x : ℝ) :
    (detectorPolynomial a theta Q).eval x =
      ∑ j ∈ Finset.Icc (detectorIndex theta Q) Q, binomialWeight (x/a) Q j := by
  simp only [detectorPolynomial,Polynomial.eval_finsetSum]
  apply sum_congr rfl
  intro j _
  simp only [Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_pow,Polynomial.eval_X,
    Polynomial.eval_sub,Polynomial.eval_one,binomialWeight]
  rw [div_eq_inv_mul]

theorem detectorPolynomial_natDegree_le (a theta : ℝ) (Q : ℕ) :
    (detectorPolynomial a theta Q).natDegree ≤ Q := by
  unfold detectorPolynomial
  apply Polynomial.natDegree_sum_le_of_forall_le
  intro j hj
  have hJ := (Finset.mem_Icc.mp hj).2
  have hX : (C a⁻¹*Polynomial.X).natDegree ≤ 1 := by
    exact (natDegree_mul_le).trans (by simp)
  have hBase : (1-C a⁻¹*Polynomial.X).natDegree ≤ 1 :=
    (natDegree_sub_le _ _).trans (by simpa using hX)
  calc
    _ ≤ (C (Q.choose j:ℝ)*(C a⁻¹*Polynomial.X)^j).natDegree +
      ((1-C a⁻¹*Polynomial.X)^(Q-j)).natDegree := natDegree_mul_le
    _ ≤ (C (Q.choose j:ℝ)).natDegree + ((C a⁻¹*Polynomial.X)^j).natDegree +
      ((1-C a⁻¹*Polynomial.X)^(Q-j)).natDegree :=
      Nat.add_le_add_right (natDegree_mul_le) _
    _ ≤ j+(Q-j) := by
      rw [natDegree_C,zero_add]
      apply Nat.add_le_add
      · exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left j hX)
      · exact (natDegree_pow_le).trans (by simpa using Nat.mul_le_mul_left (Q-j) hBase)
    _ = Q := Nat.add_sub_of_le hJ

theorem detectorPolynomial_bounds (a theta : ℝ) (ha : 0 < a) (Q : ℕ)
    {x : ℝ} (hx : x ∈ Set.Icc 0 a) :
    0 ≤ (detectorPolynomial a theta Q).eval x ∧ (detectorPolynomial a theta Q).eval x ≤ 1 := by
  have hq : x/a ∈ Set.Icc 0 1 := ⟨div_nonneg hx.1 ha.le,(div_le_one ha).mpr hx.2⟩
  rw [detectorPolynomial_eval_binomial]
  refine ⟨sum_nonneg (fun _ _ => binomialWeight_nonneg (x/a) hq _ _),?_⟩
  rw [← binomialWeight_sum_range (x/a) Q]
  apply sum_le_sum_of_subset_of_nonneg
  · intro j hj
    exact mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  · exact fun j _ _ => binomialWeight_nonneg (x/a) hq Q j

theorem detectorPolynomial_eval_endpoint (a theta : ℝ) (ha : 0 < a) (Q : ℕ)
    (hk : detectorIndex theta Q ≤ Q) :
    (detectorPolynomial a theta Q).eval a = 1 := by
  rw [detectorPolynomial_eval_binomial,div_self ha.ne',sum_eq_single Q]
  · simp [binomialWeight]
  · intro j hj hjne
    have hlt : j < Q := lt_of_le_of_ne (Finset.mem_Icc.mp hj).2 hjne
    simp [binomialWeight,Nat.sub_ne_zero_of_lt hlt]
  · exact fun h => False.elim (h (Finset.mem_Icc.mpr ⟨hk,le_rfl⟩))

theorem detectorPolynomial_above_threshold
    (a theta d : ℝ) (ha : 0 < a) (hd : 0 ≤ d) (Q : ℕ)
    (hk : detectorIndex theta Q ≤ Q) (x : ℝ) (hx : x ∈ Set.Icc 0 a)
    (hThreshold : theta+d ≤ x/a) :
    1-exp (-2*(Q:ℝ)*d^2) ≤ (detectorPolynomial a theta Q).eval x := by
  let k := detectorIndex theta Q
  let q := x/a
  have hq : q ∈ Set.Icc 0 1 := ⟨div_nonneg hx.1 ha.le,(div_le_one ha).mpr hx.2⟩
  have hK : Finset.range k ⊆ range (Q+1) := by
    intro j hj
    exact mem_range.mpr ((mem_range.mp hj).trans_le (Nat.le_succ_of_le hk))
  have hL := binomialWeight_lower_tail q hq Q (range k) hK d hd (fun j hj => by
    have hlt : (j:ℝ) < theta*(Q:ℝ) := (Nat.lt_ceil).mp (mem_range.mp hj)
    have hh : theta ≤ q-d := by linarith only [hThreshold]
    exact hlt.le.trans (by simpa only [mul_comm] using
      mul_le_mul_of_nonneg_left hh (Nat.cast_nonneg Q)))
  have hComp : range (Q+1) \ range k = Finset.Icc k Q := by
    ext j
    simp only [Finset.mem_sdiff,Finset.mem_range,Finset.mem_Icc]
    omega
  have hFull : (∑ j ∈ Finset.Icc k Q,binomialWeight q Q j) +
      (∑ j ∈ range k,binomialWeight q Q j) = 1 := by
    rw [←hComp,sum_sdiff hK,binomialWeight_sum_range]
  rw [detectorPolynomial_eval_binomial]
  change 1-exp (-2*(Q:ℝ)*d^2) ≤ ∑ j ∈ Finset.Icc k Q,binomialWeight q Q j
  linarith only [hFull,hL]

private theorem binomialWeight_div_eq (a x : ℝ) (ha : 0 < a) (hx : 0 < x)
    (Q j : ℕ) (hj : 1 ≤ j) (hjQ : j ≤ Q) :
    binomialWeight (x/a) Q j / x =
      (Q:ℝ)/(a*(j:ℝ)) * binomialWeight (x/a) (Q-1) (j-1) := by
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hChoose := Nat.choose_mul (n := Q) (k := j) (s := 1) hj
  simp only [Nat.choose_one_right] at hChoose
  have hChooseR : (Q.choose j : ℝ)*(j:ℝ) =
      (Q:ℝ)*((Q-1).choose (j-1):ℝ) := by exact_mod_cast hChoose
  have hCoeff : (Q.choose j:ℝ) = (Q:ℝ)*((Q-1).choose (j-1):ℝ)/(j:ℝ) :=
    (eq_div_iff hj'.ne').2 hChooseR
  have hPow : (x/a)^j = (x/a)^(j-1)*(x/a) := by
    calc
      _ = (x/a)^((j-1)+1) := congrArg ((x/a)^·) (Nat.sub_add_cancel hj).symm
      _ = _ := pow_succ _ _
  unfold binomialWeight
  rw [hCoeff,hPow,show Q-1-(j-1)=Q-j by omega]
  field_simp [ha.ne',hx.ne',hj'.ne']

private theorem detector_lowered_sum (Q k : ℕ) (hQ : 1 ≤ Q) (hk : 1 ≤ k) (f : ℕ → ℝ) :
    (∑ j ∈ Finset.Icc k Q, f (j-1)) =
      ∑ j ∈ Finset.Icc (k-1) (Q-1), f j := by
  apply sum_bij (fun j _ => j-1)
  · intro j hj
    have h := Finset.mem_Icc.mp hj
    exact Finset.mem_Icc.mpr (by omega)
  · intro i hi j hj hij
    have h1 := (Finset.mem_Icc.mp hi).1
    have h2 := (Finset.mem_Icc.mp hj).1
    omega
  · intro j hj
    have h := Finset.mem_Icc.mp hj
    exact ⟨j+1, Finset.mem_Icc.mpr (by omega),Nat.add_sub_cancel j 1⟩
  · intro j _
    rfl

/-- The original quotient expressed in the one-step-lowered binomial basis.
This gives its actual coefficients on the smaller trial number. -/
theorem detectorQuotient_eval_lowered (a θ : ℝ) (ha : 0 < a) (Q : ℕ) (hQ : 1 ≤ Q)
    (hk : 1 ≤ detectorIndex θ Q) (x : ℝ) (hx : 0 < x) :
    (detectorQuotient a θ Q).eval x =
      ∑ j ∈ Finset.Icc (detectorIndex θ Q-1) (Q-1),
        (Q:ℝ)/(a*((j+1:ℕ):ℝ)) * binomialWeight (x/a) (Q-1) j := by
  rw [detectorQuotient_eval a θ Q hk x hx.ne',detectorPolynomial_eval_binomial,sum_div]
  rw [←detector_lowered_sum Q _ hQ hk]
  apply sum_congr rfl
  intro j hj
  have hJ : 1 ≤ j := hk.trans (Finset.mem_Icc.mp hj).1
  rw [binomialWeight_div_eq a x ha hx Q j hJ (Finset.mem_Icc.mp hj).2,
    Nat.sub_add_cancel hJ]

/-- After removing the exact factor X, the original detector is dominated
by a binomial tail with both trial number and threshold lowered by one. -/
theorem detectorQuotient_le_lowered_tail (a theta : ℝ) (ha : 0 < a) (ht : 0 < theta)
    (Q : ℕ) (hQ : 1 ≤ Q) (hk : 1 ≤ detectorIndex theta Q) (x : ℝ) (hx : x ∈ Set.Ioc 0 a) :
    |(detectorQuotient a theta Q).eval x| ≤
      (a*theta)⁻¹ * ∑ j ∈ Finset.Icc (detectorIndex theta Q-1) (Q-1),
        binomialWeight (x/a) (Q-1) j := by
  have hq : x/a ∈ Set.Icc 0 1 := ⟨div_nonneg hx.1.le ha.le,(div_le_one ha).mpr hx.2⟩
  have hpNonneg := (detectorPolynomial_bounds a theta ha Q
    (show x ∈ Set.Icc 0 a from ⟨hx.1.le,hx.2⟩)).1
  rw [detectorQuotient_eval a theta Q hk x hx.1.ne',
    abs_of_nonneg (div_nonneg hpNonneg hx.1.le),detectorPolynomial_eval_binomial,sum_div]
  calc
    _ ≤ ∑ j ∈ Finset.Icc (detectorIndex theta Q) Q,
        (a*theta)⁻¹ * binomialWeight (x/a) (Q-1) (j-1) := by
      apply sum_le_sum
      intro j hj
      obtain ⟨hjk,hjQ⟩ := Finset.mem_Icc.mp hj
      have hjOne := hk.trans hjk
      have hj' : 0 < (j:ℝ) := by exact_mod_cast hjOne
      have hθ : theta*(Q:ℝ) ≤ (j:ℝ) :=
        (Nat.le_ceil _).trans (by exact_mod_cast hjk)
      have hFrac : (Q:ℝ)/(a*(j:ℝ)) ≤ (a*theta)⁻¹ := by
        apply (div_le_iff₀ (mul_pos ha hj')).mpr
        rw [←div_eq_inv_mul,le_div_iff₀ (mul_pos ha ht)]
        calc
          _ = a*(theta*(Q:ℝ)) := by ring
          _ ≤ _ := mul_le_mul_of_nonneg_left hθ ha.le
      rw [binomialWeight_div_eq a x ha hx.1 Q j hjOne hjQ]
      exact mul_le_mul_of_nonneg_right hFrac (binomialWeight_nonneg _ hq _ _)
    _ = _ := by
      rw [←mul_sum,detector_lowered_sum Q _ hQ hk]

theorem detectorIndex_bounds (theta : ℝ) (ht : theta ∈ Set.Ioo 0 1)
    (Q : ℕ) (hQ : 1 ≤ Q) : 1 ≤ detectorIndex theta Q ∧ detectorIndex theta Q ≤ Q := by
  have hQr : (0:ℝ) < Q := by exact_mod_cast (show 0 < Q by omega)
  exact ⟨Nat.ceil_pos.mpr (mul_pos ht.1 hQr),Nat.ceil_le.mpr
    (mul_le_of_le_one_left hQr.le ht.2.le)⟩

private theorem detectorQuotient_closed_bound (a θ : ℝ) (Q : ℕ)
    (b D : ℝ) (hb : 0 < b)
    (hPos : ∀ x ∈ Set.Ioc 0 b, |(detectorQuotient a θ Q).eval x| ≤ D) :
    ∀ x ∈ Set.Icc 0 b, |(detectorQuotient a θ Q).eval x| ≤ D := by
  intro x hx
  have hSet : IsClosed {x : ℝ | |(detectorQuotient a θ Q).eval x| ≤ D} :=
    isClosed_le (detectorQuotient a θ Q).continuous.abs continuous_const
  apply closure_minimal hPos hSet
  rwa [closure_Ioc hb.ne]

theorem detectorQuotient_uniform_bound (a θ : ℝ) (ha : 0 < a)
    (ht : θ ∈ Set.Ioo 0 1) (Q : ℕ) (hQ : 1 ≤ Q) :
    ∀ x ∈ Set.Icc 0 a, |(detectorQuotient a θ Q).eval x| ≤ (a*θ)⁻¹ := by
  have hk := (detectorIndex_bounds θ ht Q hQ).1
  apply detectorQuotient_closed_bound a θ Q a _ ha
  intro x hx
  have hq : x/a ∈ Set.Icc 0 1 := ⟨div_nonneg hx.1.le ha.le,(div_le_one ha).mpr hx.2⟩
  apply (detectorQuotient_le_lowered_tail a θ ha ht.1 Q hQ hk x hx).trans
  conv_rhs => rw [← mul_one (a*θ)⁻¹,← binomialWeight_sum_range (x/a) (Q-1)]
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mul_nonneg ha.le ht.1.le))
  apply sum_le_sum_of_subset_of_nonneg
  · intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  · exact fun i _ _ => binomialWeight_nonneg (x/a) hq _ i

theorem detectorQuotient_small_axis_bound (a θ d : ℝ) (ha : 1 < a)
    (ht : θ ∈ Set.Ioo 0 1) (hd : 0 < d) (hSmall : 1/a ≤ θ-d)
    (Q : ℕ) (hQ : 2 ≤ Q) (hWindow : 2*(1-θ) ≤ d*((Q:ℝ)-1)) :
    ∀ x ∈ Set.Icc 0 1, |(detectorQuotient a θ Q).eval x| ≤
      (a*θ)⁻¹*exp (-(d^2/4)*(Q:ℝ)) := by
  have hQ1 : 1 ≤ Q := by omega
  have hk := (detectorIndex_bounds θ ht Q hQ1).1
  have hA : 0 < a := zero_lt_one.trans ha
  apply detectorQuotient_closed_bound a θ Q 1 _ zero_lt_one
  intro x hx
  let q := x/a
  let k := detectorIndex θ Q
  have hQa : ((Q-1:ℕ):ℝ) = (Q:ℝ)-1 := by rw [Nat.cast_sub hQ1,Nat.cast_one]
  have hxA : x ∈ Set.Ioc 0 a := ⟨hx.1,hx.2.trans ha.le⟩
  have hq : q ∈ Set.Icc 0 1 := ⟨div_nonneg hx.1.le hA.le,(div_le_one hA).mpr hxA.2⟩
  have hqSmall : q ≤ θ-d := ((div_le_div_iff_of_pos_right hA).mpr hx.2).trans hSmall
  apply (detectorQuotient_le_lowered_tail a θ hA ht.1 Q hQ1 hk x hxA).trans
  apply mul_le_mul_of_nonneg_left _ (inv_nonneg.mpr (mul_nonneg hA.le ht.1.le))
  have hSubset : Finset.Icc (k-1) (Q-1) ⊆ range ((Q-1)+1) := by
    intro i hi
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hi).2)
  have hTail := binomialWeight_upper_tail q hq (Q-1) _ hSubset (d/2) (by positivity)
    (fun i hi => by
      have hFloor : θ*(Q:ℝ) ≤ (k:ℝ) := Nat.le_ceil _
      have hI : ((k-1:ℕ):ℝ) ≤ (i:ℝ) := by
        exact_mod_cast (Finset.mem_Icc.mp hi).1
      rw [Nat.cast_sub hk,Nat.cast_one] at hI
      rw [hQa]
      have hQm : 0 ≤ (Q:ℝ)-1 := sub_nonneg.mpr (by exact_mod_cast hQ1)
      have hMul := mul_le_mul_of_nonneg_left
        (show q+d/2 ≤ θ-d/2 by linarith only [hqSmall]) hQm
      nlinarith only [hMul,hFloor,hI,hWindow])
  refine hTail.trans (exp_le_exp.mpr ?_)
  have hQr : (2:ℝ) ≤ Q := by exact_mod_cast hQ
  rw [hQa]
  have h := mul_nonneg (sq_nonneg d) (show (0:ℝ) ≤ (Q:ℝ)-2 by linarith)
  nlinarith only [h]

end WP.V5.Spectral.ActualTraceReview
