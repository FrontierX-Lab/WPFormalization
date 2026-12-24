import Papers.WP.Proof.Analysis.Painleve.CCH.LogRadiusPositiveSuffixVolterra

/-! The actual ordinary continuation on the three final positive pieces.
The dynamic energy is unrestricted by any upper half-plane premise. -/
noncomputable section
namespace WP.Analysis.PainlevePositiveSuffix
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainleveCriticalSegment PainleveBorel PainleveNativeEnergy
open PainleveNativeElliptic PainleveNote9FullDomain PainleveNativeActual
open scoped Topology

def suffixCurveX (x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ := x + prefixCurveState f t 0
def suffixCurveS (s x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ := s + prefixCurveState f t 1 / x
def suffixCurveV (i : Fin 3) (s x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  prefixAnchoredRoot (suffixReferenceRoot i s t) x (prefixCurveState f t 1)
def suffixCurveD (i : Fin 3) (s x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  suffixVelocity i t / suffixCurveV i s x f t

lemma suffixCurveX_continuous (x : ℂ) (f : PrefixSpace) : Continuous (suffixCurveX x f) :=
  continuous_const.add ((continuous_apply 0).comp (prefixCurveState_continuous f))

lemma suffixAnchoredRoot_actual_cubic (i : Fin 3) {s x : ℂ} (hx : x ≠ 0)
    (hs : ‖s‖ ≤ 1 / 200) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (B : ℂ) :
    prefixAnchoredRoot (suffixReferenceRoot i s t) x B ^ 2 =
      nativeCubic (suffixCoordinate i t) (s + B / x) := by
  have hr : suffixReferenceRoot i s t ≠ 0 := norm_pos_iff.mp
    (lt_of_lt_of_le (by norm_num) (suffix_reference_norm_lower i hs ht))
  rw [prefixAnchoredRoot_square hr hx, suffix_reference_square]
  unfold nativeCubic
  ring

lemma suffixCurve_state_derivative (i : Fin 3) (s x : ℂ) (hx : x ≠ 0)
    (f : PrefixSpace) (hf : ‖f‖ ≤ suffixRadius ‖x‖)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (uniformSuffixField (suffixRadius ‖x‖) i s x (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (prefixCurveState f)
      (prefixScaledField (suffixVelocity i t) (suffixReferenceRoot i s t) x
        (prefixCurveState f t)) (Icc (0 : ℝ) 1) t := by
  have hh := hdf ⟨t, ht⟩
  change HasDerivWithinAt (prefixCurveState f)
    (prefixNormalizedField (suffixVelocity i t) (suffixReferenceRoot i s t) x (f ⟨t, ht⟩))
      (Icc (0 : ℝ) 1) t at hh
  rw [prefixNormalizedField_eq _ _ _ hx, ← prefixCurveState_at f ht] at hh
  exact hh

set_option maxHeartbeats 800000 in
-- Differentiate the same nonvanishing moving cubic to obtain the candidate native velocity.
lemma suffixCurve_candidate_system (i : Fin 3) {s x : ℂ} (hsH : s ∈ note9FullDomain)
    (hs : ‖s‖ ≤ 1 / 200) (hx : x ≠ 0) (f : PrefixSpace) (hf : ‖f‖ ≤ suffixRadius ‖x‖)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (uniformSuffixField (suffixRadius ‖x‖) i s x (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (1 + prefixCurveState f t 1 / (x * suffixReferenceRoot i s t ^ 2)).re)
    (hVn : ∀ t ∈ Icc (0 : ℝ) 1, suffixCurveV i s x f t ≠ 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (suffixCurveX x f) (suffixCurveD i s x f t)
      (Icc (0 : ℝ) 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (suffixCurveS s x f)
      (suffixVelocity i t * (-2 * suffixCurveV i s x f t / suffixCurveX x f t +
        (784 / 625 : ℂ) / suffixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (candidatePrefixPathJet (suffixCoordinate i) (suffixCurveV i s x f))
        (prefixTimedNativeRHS (suffixCurveX x f) (suffixCurveD i s x f) t
          (candidatePrefixPathJet (suffixCoordinate i) (suffixCurveV i s x f) t))
        (Icc (0 : ℝ) 1) t := by
  have hdstate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    suffixCurve_state_derivative i s x hx f hf hdf ht
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (suffixCurveX x f) (suffixCurveD i s x f t) (Icc (0 : ℝ) 1) t := by
    have hd := (hasDerivWithinAt_pi.mp (hdstate t ht) (0 : Fin 2)).const_add x
    exact hd
  have hS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt (suffixCurveS s x f)
      (suffixVelocity i t * (-2 * suffixCurveV i s x f t / suffixCurveX x f t +
        (784 / 625 : ℂ) / suffixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t := by
    have hd := ((hasDerivWithinAt_pi.mp (hdstate t ht) (1 : Fin 2)).div_const x).const_add s
    convert hd using 1
    · rfl
    · exact (prefixScaledField_energy hx (prefixCurveState f t)).symm
  refine ⟨hX, hS, ?_⟩
  intro t ht
  have hrD := suffixReferenceRoot_differentiable i hsH ht
  have hrn : suffixReferenceRoot i s t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (suffix_reference_norm_lower i hs ht))
  have hBdiff : DifferentiableWithinAt ℝ (fun u => prefixCurveState f u 1)
      (Icc (0 : ℝ) 1) t := (hasDerivWithinAt_pi.mp (hdstate t ht) 1).differentiableWithinAt
  have hQdiff : DifferentiableWithinAt ℝ
      (fun u => 1 + prefixCurveState f u 1 / (x * suffixReferenceRoot i s u ^ 2))
      (Icc (0 : ℝ) 1) t := (differentiableWithinAt_const (1 : ℂ)).add
        (hBdiff.div ((differentiableWithinAt_const x).mul (hrD.differentiableWithinAt.pow 2))
          (mul_ne_zero hx (pow_ne_zero 2 hrn)))
  have hVdiff : DifferentiableWithinAt ℝ (suffixCurveV i s x f) (Icc (0 : ℝ) 1) t :=
    hrD.differentiableWithinAt.mul (((Complex.differentiableAt_sqrt
      (Or.inl (hcut t ht))).restrictScalars ℝ).comp_differentiableWithinAt t hQdiff)
  have hv := hVdiff.hasDerivWithinAt
  have hγ := (suffixCoordinate_hasDerivAt i t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hsq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      suffixCurveV i s x f u ^ 2 = suffixCurveS s x f u + suffixCoordinate i u ^ 2 +
        suffixCoordinate i u ^ 3 / 3 := by
    have hh := suffixAnchoredRoot_actual_cubic i hx hs hu (prefixCurveState f u 1)
    dsimp only [suffixCurveV, suffixCurveS]
    rw [hh]
    unfold nativeCubic
    ring
  have hcubic := (((hS t ht).add (hγ.pow 2)).add ((hγ.pow 3).div_const 3)).congr_of_mem
    (fun u hu => hsq u hu) ht
  have heq := (uniqueDiffOn_Icc_zero_one t ht).eq_deriv (Icc (0 : ℝ) 1) (hv.pow 2) hcubic
  have hvel : derivWithin (suffixCurveV i s x f) (Icc (0 : ℝ) 1) t =
      suffixCurveD i s x f t * (suffixCoordinate i t + suffixCoordinate i t ^ 2 / 2 -
        suffixCurveV i s x f t / suffixCurveX x f t +
          (392 / 625 : ℂ) / suffixCurveX x f t ^ 4) := by
    apply (mul_left_cancel₀ (hVn t ht))
    have hcancel : suffixCurveV i s x f t *
        (suffixVelocity i t / suffixCurveV i s x f t) = suffixVelocity i t := by
      field_simp [hVn t ht]
    change suffixCurveV i s x f t * derivWithin (suffixCurveV i s x f)
      (Icc (0 : ℝ) 1) t = suffixCurveV i s x f t *
        ((suffixVelocity i t / suffixCurveV i s x f t) * _)
    rw [← mul_assoc, hcancel]
    linear_combination heq / 2
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivWithinAt (suffixCoordinate i)
      (suffixCurveD i s x f t * suffixCurveV i s x f t) (Icc (0 : ℝ) 1) t
    convert hγ using 1
    unfold suffixCurveD
    field_simp [hVn t ht]
  · change HasDerivWithinAt (suffixCurveV i s x f)
      (suffixCurveD i s x f t * (suffixCoordinate i t + suffixCoordinate i t ^ 2 / 2 -
        suffixCurveV i s x f t / suffixCurveX x f t +
          (392 / 625 : ℂ) / suffixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t
    rwa [hvel] at hv

def IsActualSuffixPiece (i : Fin 3) (s x : ℂ) (b : PrefixState) (f : PrefixSpace) : Prop :=
  ‖f‖ ≤ ‖b‖ + 10000 ∧ f ⟨0, by norm_num⟩ = b ∧
  ∀ t ∈ Icc (0 : ℝ) 1,
    AnalyticAt ℂ (actualNativeSolution .upper) (suffixCurveX x f t) ∧
    actualNativeSolution .upper (suffixCurveX x f t) = suffixCoordinate i t ∧
    deriv (actualNativeSolution .upper) (suffixCurveX x f t) = suffixCurveV i s x f t ∧
    actualNativeEnergy .upper (suffixCurveX x f t) = suffixCurveS s x f t ∧
    (1 / 40 : ℝ) ≤ ‖suffixCurveV i s x f t‖ ∧
    ‖suffixCurveX x f t - x‖ ≤ ‖b‖ + 10000 ∧
    ‖suffixCurveS s x f t - s‖ ≤ (‖b‖ + 10000) / ‖x‖ ∧
    suffixCurveX x f t = suffixCurveX x f 0 +
      ∫ u : ℝ in (0 : ℝ)..t, suffixCurveD i s x f u ∧
    suffixCurveS s x f t = suffixCurveS s x f 0 +
      ∫ u : ℝ in (0 : ℝ)..t, suffixVelocity i u *
        (-2 * suffixCurveV i s x f u / suffixCurveX x f u +
          (784 / 625 : ℂ) / suffixCurveX x f u ^ 4)

set_option maxHeartbeats 800000 in
-- The log-ball bounds supply the continuous-path continuation theorem.
theorem exists_actual_log_suffix_piece : ∃ T : ℝ, 0 < T ∧
    ∀ (i : Fin 3) (s x : ℂ), s ∈ note9FullDomain → ‖s‖ ≤ 1 / 200 → T ≤ ‖x‖ →
      x.im ≤ -‖x‖ / 2 → ∀ b : PrefixState, ‖b‖ + 10000 ≤ suffixRadius ‖x‖ →
      AnalyticAt ℂ (actualNativeSolution .upper) (x + b 0) →
      actualNativeSolution .upper (x + b 0) = suffixCoordinate i 0 →
      deriv (actualNativeSolution .upper) (x + b 0) =
        prefixAnchoredRoot (suffixReferenceRoot i s 0) x (b 1) →
      ∃ f : PrefixSpace, IsActualSuffixPiece i s x b f := by
  obtain ⟨T₀, hT₀, hflow⟩ := exists_log_suffix_flow
  obtain ⟨T₁, _, htube⟩ := exists_log_suffix_tube
  refine ⟨max T₀ T₁, hT₀.trans_le (le_max_left _ _), ?_⟩
  intro i s x hsH hs hx him b hb ha0 hh0 hv0
  obtain ⟨f, hf, hfn, hf0, _hint, hdf, hR, hRquarter, hρ⟩ :=
    hflow i s x hsH hs ((le_max_left _ _).trans hx) b hb
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  have hstate (t : ℝ) (j : Fin 2) : ‖prefixCurveState f t j‖ ≤ suffixRadius ‖x‖ :=
    (norm_le_pi_norm _ j).trans ((prefixCurveState_norm f t).trans hf)
  have htube' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    htube i s x hs ((le_max_right _ _).trans hx) t ht _ (hstate t 1)
  have hvl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      (1 / 40 : ℝ) ≤ ‖suffixCurveV i s x f t‖ := (htube' t ht).1
  have hvu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖suffixCurveV i s x f t‖ ≤ 40 := (htube' t ht).2.1
  have hVn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : suffixCurveV i s x f t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hvl t ht))
  have hcut (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < (1 + prefixCurveState f t 1 / (x * suffixReferenceRoot i s t ^ 2)).re := by
    have hh := (abs_le.mp (Complex.abs_re_le_norm
      (prefixCurveState f t 1 / (x * suffixReferenceRoot i s t ^ 2)))).1
    simp only [Complex.add_re, Complex.one_re]
    linarith [(htube' t ht).2.2]
  obtain ⟨hXd, hSd, hcd⟩ := suffixCurve_candidate_system i hsH hs hx0 f hf hdf hcut hVn
  have hXnorm (t : ℝ) : 1 ≤ ‖suffixCurveX x f t‖ := by
    have hh := norm_sub_norm_le x (-prefixCurveState f t 0)
    rw [norm_neg, sub_neg_eq_add] at hh
    change 1 ≤ ‖x + prefixCurveState f t 0‖
    linarith [hstate t 0]
  have hslit (t : ℝ) : suffixCurveX x f t / (PainleveNativeActual.action : ℂ) ∈ slitPlane := by
    have hIm : (suffixCurveX x f t).im < 0 := by
      have hh := (le_abs_self (prefixCurveState f t 0).im).trans (Complex.abs_im_le_norm _)
      change x.im + (prefixCurveState f t 0).im < 0
      linarith [hstate t 0]
    right
    simpa only [Complex.div_ofReal_im] using div_ne_zero hIm.ne PainleveNativeActual.action_pos.ne'
  have hDn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖suffixCurveD i s x f t‖ ≤ 1200 := by
    rw [suffixCurveD, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (hVn t ht))).mpr
    linarith [suffixVelocity_norm_upper i t, hvl t ht]
  have hcn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖candidatePrefixPathJet (suffixCoordinate i) (suffixCurveV i s x f) t‖ ≤ 40 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    fin_cases j
    · change ‖suffixCoordinate i t‖ ≤ 40
      linarith [suffixCoordinate_norm_upper i ht]
    · exact hvu t ht
  have hc : ContinuousOn (candidatePrefixPathJet (suffixCoordinate i) (suffixCurveV i s x f))
      (Icc (0 : ℝ) 1) := fun t ht => (hcd t ht).continuousWithinAt
  have hzero : prefixCurveState f 0 = b := by rw [prefixCurveState_at f (by norm_num), hf0]
  have hX0 : suffixCurveX x f 0 = x + b 0 := by dsimp only [suffixCurveX]; rw [hzero]
  have hY0 : actualPrefixPathJet (suffixCurveX x f) 0 =
      candidatePrefixPathJet (suffixCoordinate i) (suffixCurveV i s x f) 0 := by
    ext j
    fin_cases j
    · change actualNativeSolution .upper (suffixCurveX x f 0) = suffixCoordinate i 0
      rwa [hX0]
    · change deriv (actualNativeSolution .upper) (suffixCurveX x f 0) = suffixCurveV i s x f 0
      dsimp only [suffixCurveV]
      rw [hX0, hzero]
      exact hv0
  have hmatch := actual_upper_identify_continuous_path_finite
    (suffixCurveX x f) (suffixCurveD i s x f)
    (suffixCoordinate i) (suffixCurveV i s x f) (by norm_num : (0 : ℝ) ≤ 1200)
    (suffixCurveX_continuous x f) hc
    (fun t _ => hslit t) (fun t _ => hXnorm t) hDn
    (fun t ht => suffixCoordinate_norm_upper i ht) hcn hXd hcd (hX0 ▸ ha0) hY0
  have hVc : ContinuousOn (suffixCurveV i s x f) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hasDerivWithinAt_pi.mp (hcd t ht) (1 : Fin 2)).continuousWithinAt
  have hXc : ContinuousOn (suffixCurveX x f) (Icc (0 : ℝ) 1) :=
    (suffixCurveX_continuous x f).continuousOn
  have hXnz (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : suffixCurveX x f t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hXnorm t))
  have hDc : ContinuousOn (suffixCurveD i s x f) (Icc (0 : ℝ) 1) :=
    (suffixVelocity_continuous i).continuousOn.div hVc hVn
  have hEc : ContinuousOn (fun t => suffixVelocity i t *
      (-2 * suffixCurveV i s x f t / suffixCurveX x f t +
        (784 / 625 : ℂ) / suffixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) :=
    (suffixVelocity_continuous i).continuousOn.mul
      (((continuousOn_const.mul hVc).div hXc hXnz).add
        (continuousOn_const.div (hXc.pow 4) (fun t ht => pow_ne_zero 4 (hXnz t ht))))
  have hSc : ContinuousOn (suffixCurveS s x f) (Icc (0 : ℝ) 1) :=
    fun t ht => (hSd t ht).continuousWithinAt
  have hXI := prefix_integral_of_within _ _ hXc hDc hXd
  have hSI := prefix_integral_of_within _ _ hSc hEc hSd
  refine ⟨f, hfn, hf0, ?_⟩
  intro t ht
  have hm := hmatch t ht
  have hval := congrArg (fun Y : PrefixState => Y 0) hm.2
  have hvel := congrArg (fun Y : PrefixState => Y 1) hm.2
  change actualNativeSolution .upper (suffixCurveX x f t) = suffixCoordinate i t at hval
  change deriv (actualNativeSolution .upper) (suffixCurveX x f t) = suffixCurveV i s x f t at hvel
  have henergy : actualNativeEnergy .upper (suffixCurveX x f t) = suffixCurveS s x f t := by
    unfold actualNativeEnergy nativeEnergy nativeEnergyPolynomial
    rw [hval, hvel]
    have hh := suffixAnchoredRoot_actual_cubic i hx0 hs ht (prefixCurveState f t 1)
    dsimp only [suffixCurveV, suffixCurveS]
    rw [hh]
    unfold nativeCubic
    ring
  have hAn : ‖prefixCurveState f t 0‖ ≤ ‖b‖ + 10000 :=
    (norm_le_pi_norm _ 0).trans ((prefixCurveState_norm f t).trans hfn)
  have hBn : ‖prefixCurveState f t 1‖ ≤ ‖b‖ + 10000 :=
    (norm_le_pi_norm _ 1).trans ((prefixCurveState_norm f t).trans hfn)
  refine ⟨hm.1, hval, hvel, henergy, hvl t ht, ?_, ?_, hXI t ht, hSI t ht⟩
  · simpa only [suffixCurveX, add_sub_cancel_left] using hAn
  · simpa only [suffixCurveS, add_sub_cancel_left, norm_div] using
      div_le_div_of_nonneg_right hBn hxp.le

end WP.Analysis.PainlevePositiveSuffix
