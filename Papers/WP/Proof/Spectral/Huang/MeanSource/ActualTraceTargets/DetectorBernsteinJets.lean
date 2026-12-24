import Papers.WP.Proof.Spectral.Huang.MeanSource.ActualTraceTargets.DetectorBinomialOriginal
import Mathlib.RingTheory.Polynomial.Bernstein
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Analysis.Calculus.Deriv.Polynomial
import Mathlib.Analysis.Calculus.IteratedDeriv.Lemmas

/-! The finite jets below the original detector transition. The derivative
of the actual Bernstein basis propagates its support and norm estimates. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.ActualTraceReview

open Set Finset Polynomial Real

private def scaledBernstein (a : ℝ) (N i : ℕ) : Polynomial ℝ :=
  (bernsteinPolynomial ℝ N i).comp (C a⁻¹ * Polynomial.X)

private def weightedBernstein (a : ℝ) (N : ℕ) (c : ℕ → ℝ) : Polynomial ℝ :=
  ∑ i ∈ range (N+1), C (c i)*scaledBernstein a N i

private theorem scaledBernstein_eval (a : ℝ) (N i : ℕ) (x : ℝ) :
    (scaledBernstein a N i).eval x = binomialWeight (x/a) N i := by
  simp only [scaledBernstein,Polynomial.eval_comp,Polynomial.eval_mul,Polynomial.eval_C,Polynomial.eval_X,
    bernsteinPolynomial,Polynomial.eval_natCast,Polynomial.eval_pow,Polynomial.eval_sub,
    Polynomial.eval_one,binomialWeight,div_eq_inv_mul]

private theorem scaledBernstein_rate (a : ℝ) (N : ℕ) :
    C a⁻¹ * ((N:Polynomial ℝ)+1) = C (((N:ℝ)+1)/a) := by
  simp only [div_eq_inv_mul,map_mul,map_add,map_natCast,map_one]

private theorem scaledBernstein_succ_derivative (a : ℝ) (N i : ℕ) :
    derivative (scaledBernstein a (N+1) (i+1)) =
      C (((N:ℝ)+1)/a)*(scaledBernstein a N i - scaledBernstein a N (i+1)) := by
  simp only [scaledBernstein,derivative_comp,bernsteinPolynomial.derivative_succ_aux,
    derivative_C_mul,derivative_X,mul_one,mul_comp,add_comp,natCast_comp,one_comp,
    sub_comp,←mul_assoc,scaledBernstein_rate]

private theorem scaledBernstein_zero_derivative (a : ℝ) (N : ℕ) :
    derivative (scaledBernstein a (N+1) 0) =
      -C (((N:ℝ)+1)/a)*scaledBernstein a N 0 := by
  simp only [scaledBernstein,derivative_comp,bernsteinPolynomial.derivative_zero,
    derivative_C_mul,derivative_X,mul_one,mul_comp,add_comp,one_comp,natCast_comp,neg_comp,
    Nat.add_sub_cancel_right,Nat.cast_add,Nat.cast_one,mul_neg,←mul_assoc,scaledBernstein_rate,neg_mul]

private theorem weightedBernstein_succ_derivative (a : ℝ) (N : ℕ) (c : ℕ → ℝ) :
    derivative (weightedBernstein a (N+1) c) =
      weightedBernstein a N (fun i => (((N:ℝ)+1)/a)*(c (i+1)-c i)) := by
  let b := scaledBernstein a N
  let r := ((N:ℝ)+1)/a
  let f := fun i => C (c i)*b i
  let s := ∑ i ∈ range (N+1), C (c (i+1))*b i
  have hLast : f (N+1) = 0 := by
    dsimp only [f,b,scaledBernstein]
    rw [bernsteinPolynomial.eq_zero_of_lt ℝ (Nat.lt_succ_self N),zero_comp,mul_zero]
  have hShift : (∑ i ∈ range (N+1),f i) =
      (∑ i ∈ range (N+1), f (i+1)) + f 0 := by
    have h := sum_range_succ f (N+1)
    rw [hLast,add_zero,sum_range_succ'] at h
    exact h.symm
  have hL : derivative (weightedBernstein a (N+1) c) =
      C r * (s - (∑ i ∈ range (N+1),f i)) := by
    unfold weightedBernstein
    rw [map_sum,sum_range_succ']
    simp only [derivative_C_mul,scaledBernstein_succ_derivative,scaledBernstein_zero_derivative]
    change (∑ i ∈ range (N+1), C (c (i+1)) * (C r * (b i-b (i+1)))) +
      C (c 0) * (-C r*b 0) = C r * (s-∑ i∈range (N+1),f i)
    have hAdd : (∑ i ∈ range (N+1), C (c (i+1))*(C r*(b i-b (i+1)))) =
        C r * (s - ∑ i ∈ range (N+1),f (i+1)) := by
      rw [mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
      apply sum_congr rfl
      intro i _
      dsimp only [f]
      ring
    rw [hAdd,hShift]
    dsimp only [f]
    ring
  rw [hL]
  unfold weightedBernstein
  rw [mul_sub,mul_sum,mul_sum,←sum_sub_distrib]
  apply sum_congr rfl
  intro i _
  change C r*(C (c (i+1))*b i)-C r*(C (c i)*b i) = C (r*(c (i+1)-c i))*b i
  rw [map_mul,map_sub]
  ring

private theorem iteratedDeriv_eval_polynomial (p : Polynomial ℝ) (m : ℕ) :
    iteratedDeriv m (fun x => p.eval x) = fun x => ((derivative^[m]) p).eval x := by
  induction m with
  | zero => rfl
  | succ m ih =>
    rw [iteratedDeriv_succ,ih,Function.iterate_succ_apply']
    funext x
    exact Polynomial.deriv _

private def detectorJetCoeff (a θ : ℝ) (Q i : ℕ) : ℝ :=
  if detectorIndex θ Q ≤ i+1 then (Q:ℝ)/(a*((i+1:ℕ):ℝ)) else 0

private theorem detectorQuotient_eq_weightedBernstein (a θ : ℝ) (ha : 0 < a)
    (Q : ℕ) (hQ : 1 ≤ Q) (hk : 1 ≤ detectorIndex θ Q) :
    detectorQuotient a θ Q = weightedBernstein a (Q-1) (detectorJetCoeff a θ Q) := by
  apply Polynomial.eq_of_infinite_eval_eq
  let s := fun n : ℕ => (n:ℝ)+1
  have hS : Function.Injective s := by
    intro x y h
    change (x:ℝ)+1=(y:ℝ)+1 at h
    exact_mod_cast (show (x:ℝ)=(y:ℝ) by linarith)
  apply (Set.infinite_range_of_injective hS).mono
  rintro x ⟨i,rfl⟩
  have hx : 0 < s i := by dsimp only [s]; positivity
  change (detectorQuotient a θ Q).eval (s i) =
    (weightedBernstein a (Q-1) (detectorJetCoeff a θ Q)).eval (s i)
  rw [detectorQuotient_eval_lowered a θ ha Q hQ hk _ hx]
  simp only [weightedBernstein,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
    scaledBernstein_eval]
  have hSub : Finset.Icc (detectorIndex θ Q-1) (Q-1) ⊆ Finset.range ((Q-1)+1) := by
    intro j hj
    exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hj).2)
  calc
    _ = ∑ j ∈ Icc (detectorIndex θ Q-1) (Q-1),
      detectorJetCoeff a θ Q j * binomialWeight (s i/a) (Q-1) j := by
      apply sum_congr rfl
      intro j hj
      have h := (Finset.mem_Icc.mp hj).1
      rw [detectorJetCoeff,ite_eq_left (show detectorIndex θ Q ≤ j+1 by omega)]
    _ = _ := by
      apply sum_subset hSub
      intro j hj hNot
      have h := Finset.mem_range.mp hj
      have hNo : ¬ detectorIndex θ Q ≤ j+1 :=
        fun hk' => hNot (Finset.mem_Icc.mpr (by omega))
      rw [detectorJetCoeff,ite_eq_right hNo,zero_mul]

private theorem detectorJetCoeff_bound (a θ : ℝ) (ha : 0 < a) (ht : 0 < θ)
    (Q i : ℕ) : |detectorJetCoeff a θ Q i| ≤ (a*θ)⁻¹ := by
  unfold detectorJetCoeff
  split
  · rename_i hi
    have hi' : 0 < ((i+1:ℕ):ℝ) := by positivity
    rw [abs_of_nonneg (by positivity)]
    apply (div_le_iff₀ (mul_pos ha hi')).mpr
    rw [←div_eq_inv_mul,le_div_iff₀ (mul_pos ha ht)]
    have hCut : θ*(Q:ℝ) ≤ ((i+1:ℕ):ℝ) :=
      (Nat.le_ceil _).trans (by exact_mod_cast hi)
    calc
      _ = a*(θ*(Q:ℝ)) := by ring
      _ ≤ _ := mul_le_mul_of_nonneg_left hCut ha.le
  · rw [abs_zero]
    positivity

private theorem weightedBernstein_jet_support (a : ℝ) (ha : 1 ≤ a)
    (N k m : ℕ) (hm : m ≤ N) (c : ℕ → ℝ) (K : ℝ)
    (hBound : ∀ i, |c i| ≤ K) (hSupp : ∀ i < k, c i = 0) :
    ∃ d : ℕ → ℝ,
      (derivative^[m]) (weightedBernstein a N c) = weightedBernstein a (N-m) d ∧
      (∀ i, |d i| ≤ K*(2*(N:ℝ))^m) ∧ (∀ i, i+m < k → d i = 0) := by
  induction m with
  | zero =>
    exact ⟨c,by simp,by simpa using hBound,by simpa using hSupp⟩
  | succ m ih =>
    obtain ⟨d,hd,hBd,hSd⟩ := ih (by omega)
    let n := N-(m+1)
    let e := fun i => (((n:ℝ)+1)/a)*(d (i+1)-d i)
    have hN : N-m = n+1 := by dsimp only [n]; omega
    refine ⟨e,?_,?_,?_⟩
    · rw [Function.iterate_succ_apply',hd,hN,weightedBernstein_succ_derivative]
    · intro i
      have ha0 : 0 < a := zero_lt_one.trans_le ha
      have hNn : (n:ℝ)+1 ≤ N := by
        have hn : n+1 ≤ N := by omega
        exact_mod_cast hn
      have hRate : ((n:ℝ)+1)/a ≤ N :=
        (div_le_iff₀ ha0).mpr (hNn.trans
          (le_mul_of_one_le_right (Nat.cast_nonneg N) ha))
      have hRate0 : 0 ≤ ((n:ℝ)+1)/a := by positivity
      have hDelta : |d (i+1)-d i| ≤ 2*(K*(2*(N:ℝ))^m) := by
        calc
          _ ≤ |d (i+1)|+|d i| := abs_sub _ _
          _ ≤ _ := by linarith only [hBd (i+1),hBd i]
      rw [show e i=(((n:ℝ)+1)/a)*(d (i+1)-d i) from rfl,abs_mul,abs_of_nonneg hRate0]
      calc
        _ ≤ (N:ℝ)*(2*(K*(2*(N:ℝ))^m)) :=
          mul_le_mul hRate hDelta (abs_nonneg _) (Nat.cast_nonneg N)
        _ = _ := by rw [pow_succ]; ring
    · intro i hi
      change (((n:ℝ)+1)/a)*(d (i+1)-d i)=0
      rw [hSd (i+1) (by omega),hSd i (by omega),sub_self,mul_zero]

/-- Every fixed finite jet of the literal binomial quotient is exponentially
small on any fixed closed interval below its transition. -/
theorem actual_detector_below_transition_jets : binomialBelowTransitionJetsTarget := by
  intro a θ ha hθLower hθUpper m r hr hrCut
  have ha0 : 0 < a := zero_lt_one.trans ha
  have hθ : 0 < θ := (one_div_pos.mpr ha0).trans hθLower
  let d := θ-r/a
  have hd : 0 < d := sub_pos.mpr ((div_lt_iff₀ ha0).mpr (by linarith only [hrCut]))
  let K := (a*θ)⁻¹
  have hK : 0 < K := inv_pos.mpr (mul_pos ha0 hθ)
  let Q0 : ℕ := max (2*(m+1)) ⌈(m:ℝ)+1+2*((m:ℝ)+1)*(1-θ)/d⌉₊
  have hQ0 : 1 ≤ Q0 := by
    have h := le_max_left (2*(m+1)) ⌈(m:ℝ)+1+2*((m:ℝ)+1)*(1-θ)/d⌉₊
    omega
  refine ⟨K*2^(2*m),d^2/4,by positivity,by positivity,Q0,hQ0,?_⟩
  intro Q hQ j hj x hx
  have hQ1 : 1 ≤ Q := hQ0.trans hQ
  have hQWide : 2*(m+1) ≤ Q :=
    (le_max_left (2*(m+1)) ⌈(m:ℝ)+1+2*((m:ℝ)+1)*(1-θ)/d⌉₊).trans hQ
  have hQReal : (1:ℝ) ≤ Q := by exact_mod_cast hQ1
  have hCeil : (m:ℝ)+1+2*((m:ℝ)+1)*(1-θ)/d ≤ Q := by
    refine (Nat.le_ceil _).trans ?_
    exact_mod_cast (le_max_right (2*(m+1))
      ⌈(m:ℝ)+1+2*((m:ℝ)+1)*(1-θ)/d⌉₊).trans hQ
  have hWindow : 2*((m:ℝ)+1)*(1-θ) ≤ ((Q:ℝ)-(m+1))*d :=
    (div_le_iff₀ hd).mp (by linarith only [hCeil])
  let N := Q-1
  let M := N-j
  have hjN : j ≤ N := by dsimp only [N]; omega
  have hNQ : (N:ℝ) = (Q:ℝ)-1 := by
    dsimp only [N]
    rw [Nat.cast_sub hQ1, Nat.cast_one]
  have hM : (M:ℝ) = (Q:ℝ)-1-j := by
    dsimp only [M]
    rw [Nat.cast_sub hjN,hNQ]
  have hMhalf : (Q:ℝ)/2 ≤ M := by
    have hNat : Q ≤ 2*M := by dsimp only [M,N]; omega
    have hReal : (Q:ℝ) ≤ 2*(M:ℝ) := by exact_mod_cast hNat
    linarith only [hReal]
  have hThresholdShift : 2*((j:ℝ)+1)*(1-θ) ≤ (M:ℝ)*d := by
    have hjm : (j:ℝ) ≤ m := by exact_mod_cast hj
    have hFirst := mul_le_mul_of_nonneg_right
      (show 2*((j:ℝ)+1) ≤ 2*((m:ℝ)+1) by linarith only [hjm]) (sub_nonneg.mpr hθUpper.le)
    have hLast := mul_le_mul_of_nonneg_right
      (show (Q:ℝ)-((m:ℝ)+1) ≤ M by linarith only [hM,hjm]) hd.le
    exact hFirst.trans (hWindow.trans hLast)
  let k := detectorIndex θ Q
  have hk : 1 ≤ k := by
    have hPos : 0 < θ*(Q:ℝ) := mul_pos hθ (zero_lt_one.trans_le hQReal)
    have hCut : θ*(Q:ℝ) ≤ k := Nat.le_ceil _
    by_contra! h
    have hk0 : k = 0 := by omega
    rw [hk0,Nat.cast_zero] at hCut
    exact (not_le_of_gt hPos) hCut
  obtain ⟨c,hc,hcBd,hcSupp⟩ := weightedBernstein_jet_support a ha.le N (k-1) j hjN
    (detectorJetCoeff a θ Q) K (detectorJetCoeff_bound a θ ha0 hθ Q)
    (fun i hi => by
      have hNo : ¬ detectorIndex θ Q ≤ i+1 := by change ¬ k ≤ i+1; omega
      rw [detectorJetCoeff,ite_eq_right hNo])
  let q := x/a
  have hqθ : q ≤ θ-d := by
    dsimp only [q,d]
    rw [sub_sub_cancel]
    exact div_le_div_of_nonneg_right hx.2 ha0.le
  have hq : q ∈ Set.Icc (0:ℝ) 1 :=
    ⟨div_nonneg hx.1 ha0.le,by linarith only [hqθ,hd,hθUpper]⟩
  let s := (Finset.range (M+1)).filter (fun i => k-1 ≤ i+j)
  have hs : s ⊆ Finset.range (M+1) := Finset.filter_subset _ _
  have hThreshold : ∀ i ∈ s, (M:ℝ)*(q+d/2) ≤ i := by
    intro i hi
    have hIndex := (Finset.mem_filter.mp hi).2
    have hiK : k ≤ i+(j+1) := by omega
    have hiKR : (k:ℝ) ≤ (i:ℝ)+((j:ℝ)+1) := by exact_mod_cast hiK
    have hCut : θ*(Q:ℝ) ≤ k := Nat.le_ceil _
    calc
      _ ≤ (M:ℝ)*(θ-d/2) := mul_le_mul_of_nonneg_left
        (by linarith only [hqθ]) (Nat.cast_nonneg M)
      _ ≤ θ*(Q:ℝ)-((j:ℝ)+1) := by
        rw [hM] at hThresholdShift ⊢
        nlinarith only [hThresholdShift]
      _ ≤ _ := by linarith only [hCut,hiKR]
  have hTail := binomialWeight_upper_tail q hq M s hs (d/2) (by positivity) hThreshold
  have hTail' : ∑ i ∈ s, binomialWeight q M i ≤ exp (-(d^2/4)*Q) := by
    refine hTail.trans (Real.exp_le_exp.mpr ?_)
    have hmul := mul_le_mul_of_nonneg_right hMhalf (sq_nonneg d)
    nlinarith only [hmul]
  have hEval : iteratedDeriv j (fun y => (detectorQuotient a θ Q).eval y) x =
      ∑ i ∈ s, c i*binomialWeight q M i := by
    rw [iteratedDeriv_eval_polynomial,detectorQuotient_eq_weightedBernstein a θ ha0 Q hQ1 hk]
    change ((derivative^[j]) (weightedBernstein a N (detectorJetCoeff a θ Q))).eval x = _
    rw [hc]
    simp only [weightedBernstein,Polynomial.eval_finsetSum,Polynomial.eval_mul,Polynomial.eval_C,
      scaledBernstein_eval]
    symm
    apply Finset.sum_subset hs
    intro i hi hNot
    have hLow : i+j < k-1 := lt_of_not_ge
      (fun hc => hNot (Finset.mem_filter.mpr ⟨hi,hc⟩))
    rw [hcSupp i hLow,zero_mul]
  have hPow : K*(2*(N:ℝ))^j ≤ K*2^(2*m)*(Q:ℝ)^(2*m) := by
    have hN_le : (N:ℝ) ≤ Q := by linarith only [hNQ]
    calc
      _ ≤ K*(2*(Q:ℝ))^j := mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (by linarith only [hN_le]) j) hK.le
      _ ≤ K*(2*(Q:ℝ))^(2*m) := mul_le_mul_of_nonneg_left
        (pow_le_pow_right₀ (by linarith only [hQReal]) (by omega)) hK.le
      _ = _ := by rw [mul_pow,←mul_assoc]
  rw [hEval]
  calc
    _ ≤ ∑ i ∈ s, |c i*binomialWeight q M i| := Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ s, (K*(2*(N:ℝ))^j)*binomialWeight q M i := by
      apply Finset.sum_le_sum
      intro i _
      have hWi := binomialWeight_nonneg q hq M i
      rw [abs_mul,abs_of_nonneg hWi]
      exact mul_le_mul_of_nonneg_right (hcBd i) hWi
    _ = (K*(2*(N:ℝ))^j)*∑ i ∈ s, binomialWeight q M i := by rw [Finset.mul_sum]
    _ ≤ _ := mul_le_mul hPow hTail' (Finset.sum_nonneg (fun i _ => binomialWeight_nonneg q hq M i))
      (by positivity)

end WP.V5.Spectral.ActualTraceReview
