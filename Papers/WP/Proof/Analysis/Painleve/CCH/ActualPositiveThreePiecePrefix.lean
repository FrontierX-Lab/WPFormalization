import Papers.WP.Proof.Analysis.Painleve.CCH.ActualNativeContinuousPathContinuation

/-! Three actual positive based noncritical pieces, with one fixed entrance
sequence and the same energy scaling through both joins. -/
noncomputable section
namespace WP.Analysis.PainlevePositivePrefix
open Complex Set Filter Metric MeasureTheory
open PainleveBorel PainleveNativeEnergy PainleveNativeElliptic PainleveNote9FullDomain
open PainleveNativeActual PainleveEntranceEnergy PainleveLogEntrance
open scoped Topology

def prefixCurveState (f : PrefixSpace) (t : ℝ) : PrefixState := f (prefixProjection t)
def prefixCurveX (x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ := x + prefixCurveState f t 0
def prefixCurveS (s x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ := s + prefixCurveState f t 1 / x
def prefixCurveV (i : Fin 3) (s x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  prefixAnchoredRoot (prefixReferenceRoot i s t) x (prefixCurveState f t 1)
def prefixCurveD (i : Fin 3) (s x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  prefixVelocity i t / prefixCurveV i s x f t

lemma prefixCurveState_continuous (f : PrefixSpace) : Continuous (prefixCurveState f) :=
  f.continuous.comp prefixProjection_continuous

lemma prefixCurveX_continuous (x : ℂ) (f : PrefixSpace) : Continuous (prefixCurveX x f) :=
  continuous_const.add ((continuous_apply 0).comp (prefixCurveState_continuous f))

lemma prefixCurveState_norm (f : PrefixSpace) (t : ℝ) : ‖prefixCurveState f t‖ ≤ ‖f‖ :=
  f.norm_coe_le_norm _

lemma prefixCurveState_at (f : PrefixSpace) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    prefixCurveState f t = f ⟨t, ht⟩ := by
  simp only [prefixCurveState, prefixProjection, projIcc_of_mem zero_le_one ht]

lemma prefixReferenceRoot_differentiable (i : Fin 3) {s : ℂ} (hs : s ∈ note9FullDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) : DifferentiableAt ℝ (prefixReferenceRoot i s) t := by
  have hp : 1 - t ∈ Icc (0 : ℝ) 1 := ⟨by linarith [ht.2], by linarith [ht.1]⟩
  have hd : HasDerivAt (fun q : ℝ => 1 - q) (-1) t := (hasDerivAt_id t).const_sub 1
  exact (((fullPieceRoot_time_hasDerivAt (positivePieceIndex (prefixIndex i)) hs hp).scomp
    t hd).neg).differentiableAt

lemma prefixCurve_state_derivative (i : Fin 3) (s x : ℂ) (hx : x ≠ 0)
    (f : PrefixSpace) (hf : ‖f‖ ≤ 40000)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (uniformPrefixField i s x (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (prefixCurveState f)
      (prefixScaledField (prefixVelocity i t) (prefixReferenceRoot i s t) x
        (prefixCurveState f t)) (Icc (0 : ℝ) 1) t := by
  have hh := hdf ⟨t, ht⟩
  change HasDerivWithinAt (prefixCurveState f)
    (prefixNormalizedField (prefixVelocity i t) (prefixReferenceRoot i s t) x (f ⟨t, ht⟩))
      (Icc (0 : ℝ) 1) t at hh
  rw [prefixNormalizedField_eq _ _ _ hx, ← prefixCurveState_at f ht] at hh
  exact hh

set_option maxHeartbeats 800000 in
-- Differentiate the same nonvanishing moving cubic to obtain the candidate native velocity.
lemma prefixCurve_candidate_system (i : Fin 3) {s x : ℂ} (hsH : s ∈ note9FullDomain)
    (hs : ‖s‖ ≤ 1 / 200) (hx : x ≠ 0) (f : PrefixSpace) (hf : ‖f‖ ≤ 40000)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (uniformPrefixField i s x (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (1 + prefixCurveState f t 1 / (x * prefixReferenceRoot i s t ^ 2)).re)
    (hVn : ∀ t ∈ Icc (0 : ℝ) 1, prefixCurveV i s x f t ≠ 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (prefixCurveX x f) (prefixCurveD i s x f t)
      (Icc (0 : ℝ) 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (prefixCurveS s x f)
      (prefixVelocity i t * (-2 * prefixCurveV i s x f t / prefixCurveX x f t +
        (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (candidatePrefixPathJet (prefixCoordinate i) (prefixCurveV i s x f))
        (prefixTimedNativeRHS (prefixCurveX x f) (prefixCurveD i s x f) t
          (candidatePrefixPathJet (prefixCoordinate i) (prefixCurveV i s x f) t))
        (Icc (0 : ℝ) 1) t := by
  have hdstate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    prefixCurve_state_derivative i s x hx f hf hdf ht
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (prefixCurveX x f) (prefixCurveD i s x f t) (Icc (0 : ℝ) 1) t := by
    have hd := (hasDerivWithinAt_pi.mp (hdstate t ht) (0 : Fin 2)).const_add x
    exact hd
  have hS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt (prefixCurveS s x f)
      (prefixVelocity i t * (-2 * prefixCurveV i s x f t / prefixCurveX x f t +
        (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t := by
    have hd := ((hasDerivWithinAt_pi.mp (hdstate t ht) (1 : Fin 2)).div_const x).const_add s
    convert hd using 1
    · rfl
    · exact (prefixScaledField_energy hx (prefixCurveState f t)).symm
  refine ⟨hX, hS, ?_⟩
  intro t ht
  have hrD := prefixReferenceRoot_differentiable i hsH ht
  have hrn : prefixReferenceRoot i s t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (prefix_reference_norm_lower i hs ht))
  have hBdiff : DifferentiableWithinAt ℝ (fun u => prefixCurveState f u 1)
      (Icc (0 : ℝ) 1) t := (hasDerivWithinAt_pi.mp (hdstate t ht) 1).differentiableWithinAt
  have hQdiff : DifferentiableWithinAt ℝ
      (fun u => 1 + prefixCurveState f u 1 / (x * prefixReferenceRoot i s u ^ 2))
      (Icc (0 : ℝ) 1) t := (differentiableWithinAt_const (1 : ℂ)).add
        (hBdiff.div ((differentiableWithinAt_const x).mul (hrD.differentiableWithinAt.pow 2))
          (mul_ne_zero hx (pow_ne_zero 2 hrn)))
  have hVdiff : DifferentiableWithinAt ℝ (prefixCurveV i s x f) (Icc (0 : ℝ) 1) t :=
    hrD.differentiableWithinAt.mul (((Complex.differentiableAt_sqrt
      (Or.inl (hcut t ht))).restrictScalars ℝ).comp_differentiableWithinAt t hQdiff)
  have hv := hVdiff.hasDerivWithinAt
  have hγ := (prefixCoordinate_hasDerivAt i t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hsq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      prefixCurveV i s x f u ^ 2 = prefixCurveS s x f u + prefixCoordinate i u ^ 2 +
        prefixCoordinate i u ^ 3 / 3 := by
    have hh := prefixAnchoredRoot_actual_cubic i hx hs hu (prefixCurveState f u 1)
    dsimp only [prefixCurveV, prefixCurveS]
    rw [hh]
    unfold nativeCubic
    ring
  have hcubic := (((hS t ht).add (hγ.pow 2)).add ((hγ.pow 3).div_const 3)).congr_of_mem
    (fun u hu => hsq u hu) ht
  have heq := (uniqueDiffOn_Icc_zero_one t ht).eq_deriv (Icc (0 : ℝ) 1) (hv.pow 2) hcubic
  have hvel : derivWithin (prefixCurveV i s x f) (Icc (0 : ℝ) 1) t =
      prefixCurveD i s x f t * (prefixCoordinate i t + prefixCoordinate i t ^ 2 / 2 -
        prefixCurveV i s x f t / prefixCurveX x f t +
          (392 / 625 : ℂ) / prefixCurveX x f t ^ 4) := by
    apply (mul_left_cancel₀ (hVn t ht))
    have hcancel : prefixCurveV i s x f t *
        (prefixVelocity i t / prefixCurveV i s x f t) = prefixVelocity i t := by
      field_simp [hVn t ht]
    change prefixCurveV i s x f t * derivWithin (prefixCurveV i s x f)
      (Icc (0 : ℝ) 1) t = prefixCurveV i s x f t *
        ((prefixVelocity i t / prefixCurveV i s x f t) * _)
    rw [← mul_assoc, hcancel]
    linear_combination heq / 2
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivWithinAt (prefixCoordinate i)
      (prefixCurveD i s x f t * prefixCurveV i s x f t) (Icc (0 : ℝ) 1) t
    convert hγ using 1
    unfold prefixCurveD
    field_simp [hVn t ht]
  · change HasDerivWithinAt (prefixCurveV i s x f)
      (prefixCurveD i s x f t * (prefixCoordinate i t + prefixCoordinate i t ^ 2 / 2 -
        prefixCurveV i s x f t / prefixCurveX x f t +
          (392 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t
    rwa [hvel] at hv

lemma prefix_integral_of_within (F G : ℝ → ℂ)
    (hF : ContinuousOn F (Icc (0 : ℝ) 1)) (hG : ContinuousOn G (Icc (0 : ℝ) 1))
    (hd : ∀ u ∈ Icc (0 : ℝ) 1, HasDerivWithinAt F (G u) (Icc (0 : ℝ) 1) u) :
    ∀ t ∈ Icc (0 : ℝ) 1, F t = F 0 + ∫ u : ℝ in (0 : ℝ)..t, G u := by
  intro t ht
  have subI : Icc (0 : ℝ) t ⊆ Icc (0 : ℝ) 1 := Icc_subset_Icc le_rfl ht.2
  have hi := intervalIntegral.integral_eq_sub_of_hasDeriv_right_of_le ht.1 (hF.mono subI)
    (fun u hu => ((hd u (subI ⟨hu.1.le, hu.2.le⟩)).hasDerivAt
      (Icc_mem_nhds hu.1 (hu.2.trans_le ht.2))).hasDerivWithinAt)
    ((hG.mono subI).intervalIntegrable_of_Icc ht.1)
  rw [hi]
  ring

/-- A concluded, fully constructed ordinary actual piece; this predicate is
never a replacement assumption in the no-input three-piece producer. -/
def IsActualPrefixPiece (i : Fin 3) (s x : ℂ) (b : PrefixState) (f : PrefixSpace) : Prop :=
  ‖f‖ ≤ ‖b‖ + 10000 ∧ f ⟨0, by norm_num⟩ = b ∧
  ∀ t ∈ Icc (0 : ℝ) 1,
    AnalyticAt ℂ (actualNativeSolution .upper) (prefixCurveX x f t) ∧
    actualNativeSolution .upper (prefixCurveX x f t) = prefixCoordinate i t ∧
    deriv (actualNativeSolution .upper) (prefixCurveX x f t) = prefixCurveV i s x f t ∧
    actualNativeEnergy .upper (prefixCurveX x f t) = prefixCurveS s x f t ∧
    (1 / 40 : ℝ) ≤ ‖prefixCurveV i s x f t‖ ∧
    ‖prefixCurveX x f t - x‖ ≤ ‖b‖ + 10000 ∧
    ‖prefixCurveS s x f t - s‖ ≤ (‖b‖ + 10000) / ‖x‖ ∧
    prefixCurveX x f t = prefixCurveX x f 0 +
      ∫ u : ℝ in (0 : ℝ)..t, prefixCurveD i s x f u ∧
    prefixCurveS s x f t = prefixCurveS s x f 0 +
      ∫ u : ℝ in (0 : ℝ)..t, prefixVelocity i u *
        (-2 * prefixCurveV i s x f u / prefixCurveX x f u +
          (784 / 625 : ℂ) / prefixCurveX x f u ^ 4)

set_option maxHeartbeats 800000 in
-- Uniform root tubes, Banach and the genuine same-actual continuation are composed once.
theorem exists_actual_scaled_prefix_piece : ∃ T : ℝ, 0 < T ∧
    ∀ (i : Fin 3) (s x : ℂ), s ∈ note9FullDomain → ‖s‖ ≤ 1 / 200 → T ≤ ‖x‖ →
      x.im < -40001 → ∀ b : PrefixState, ‖b‖ ≤ 20000 →
      AnalyticAt ℂ (actualNativeSolution .upper) (x + b 0) →
      actualNativeSolution .upper (x + b 0) = prefixCoordinate i 0 →
      deriv (actualNativeSolution .upper) (x + b 0) =
        prefixAnchoredRoot (prefixReferenceRoot i s 0) x (b 1) →
      ∃ f : PrefixSpace, IsActualPrefixPiece i s x b f := by
  obtain ⟨T₀, hT₀, hflow⟩ := exists_uniform_scaled_piece_flow
  obtain ⟨η, hη, htube⟩ := exists_uniform_prefix_root_tube
  let T := max T₀ (max (400 * 40000 / η + 1) 100000000)
  refine ⟨T, lt_of_lt_of_le hT₀ (le_max_left _ _), ?_⟩
  intro i s x hsH hs hx him b hb ha0 hh0 hv0
  have hx₀ : T₀ ≤ ‖x‖ := (le_max_left _ _).trans hx
  have hxQ : 400 * 40000 / η + 1 ≤ ‖x‖ :=
    (le_max_left _ _).trans ((le_max_right _ _).trans hx)
  have hxM : 100000000 ≤ ‖x‖ := (le_max_right _ _).trans ((le_max_right _ _).trans hx)
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  obtain ⟨_hF, f, hf, hfn, hf0, _hint, hdf⟩ := hflow i s x hsH hs hx₀ b hb
  have hstate (t : ℝ) (j : Fin 2) : ‖prefixCurveState f t j‖ ≤ 40000 :=
    (norm_le_pi_norm _ j).trans ((prefixCurveState_norm f t).trans hf)
  have hvl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : (1 / 40 : ℝ) ≤ ‖prefixCurveV i s x f t‖ :=
    (htube 40000 (by norm_num) i s x hs hxQ t ht _ (hstate t 1)).2.1
  have hvu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖prefixCurveV i s x f t‖ ≤ 40 := by
    have hh := (htube 40000 (by norm_num) i s x hs hxQ t ht _ (hstate t 1)).2.2
    change ‖prefixAnchoredRoot (prefixReferenceRoot i s t) x (prefixCurveState f t 1)‖ ≤ 40
    linarith [prefixReferenceRoot_norm_upper i hs ht]
  have hVn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : prefixCurveV i s x f t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hvl t ht))
  have hcut (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < (1 + prefixCurveState f t 1 / (x * prefixReferenceRoot i s t ^ 2)).re := by
    have hq := prefix_ratio_bound (η := (1 / 4 : ℝ)) (by norm_num) (by norm_num)
      i hs (show 400 * (40000 : ℝ) / (1 / 4) + 1 ≤ ‖x‖ by linarith) ht (hstate t 1)
    have hh := (abs_le.mp (Complex.abs_re_le_norm
      (prefixCurveState f t 1 / (x * prefixReferenceRoot i s t ^ 2)))).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  obtain ⟨hXd, hSd, hcd⟩ := prefixCurve_candidate_system i hsH hs hx0 f hf hdf hcut hVn
  have hXnorm (t : ℝ) : 1 ≤ ‖prefixCurveX x f t‖ := by
    have hh := norm_sub_norm_le x (-prefixCurveState f t 0)
    rw [norm_neg, sub_neg_eq_add] at hh
    change 1 ≤ ‖x + prefixCurveState f t 0‖
    linarith [hstate t 0]
  have hslit (t : ℝ) : prefixCurveX x f t / (PainleveNativeActual.action : ℂ) ∈ slitPlane := by
    have hIm : (prefixCurveX x f t).im < 0 := by
      have hh := (le_abs_self (prefixCurveState f t 0).im).trans (Complex.abs_im_le_norm _)
      change x.im + (prefixCurveState f t 0).im < 0
      linarith [hstate t 0]
    right
    simpa only [Complex.div_ofReal_im] using div_ne_zero hIm.ne PainleveNativeActual.action_pos.ne'
  have hDn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖prefixCurveD i s x f t‖ ≤ 1200 := by
    rw [prefixCurveD, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (hVn t ht))).mpr
    linarith [prefixVelocity_norm_upper i t, hvl t ht]
  have hcn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖candidatePrefixPathJet (prefixCoordinate i) (prefixCurveV i s x f) t‖ ≤ 40 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    fin_cases j
    · change ‖prefixCoordinate i t‖ ≤ 40
      linarith [prefixCoordinate_norm_upper i ht]
    · exact hvu t ht
  have hc : ContinuousOn (candidatePrefixPathJet (prefixCoordinate i) (prefixCurveV i s x f))
      (Icc (0 : ℝ) 1) := fun t ht => (hcd t ht).continuousWithinAt
  have hzero : prefixCurveState f 0 = b := by rw [prefixCurveState_at f (by norm_num), hf0]
  have hX0 : prefixCurveX x f 0 = x + b 0 := by dsimp only [prefixCurveX]; rw [hzero]
  have hY0 : actualPrefixPathJet (prefixCurveX x f) 0 =
      candidatePrefixPathJet (prefixCoordinate i) (prefixCurveV i s x f) 0 := by
    ext j
    fin_cases j
    · change actualNativeSolution .upper (prefixCurveX x f 0) = prefixCoordinate i 0
      rwa [hX0]
    · change deriv (actualNativeSolution .upper) (prefixCurveX x f 0) = prefixCurveV i s x f 0
      dsimp only [prefixCurveV]
      rw [hX0, hzero]
      exact hv0
  have hmatch := actual_upper_identify_continuous_path (prefixCurveX x f) (prefixCurveD i s x f)
    (prefixCoordinate i) (prefixCurveV i s x f) (prefixCurveX_continuous x f) hc
    (fun t _ => hslit t) (fun t _ => hXnorm t) hDn
    (fun t ht => prefixCoordinate_norm_upper i ht) hcn hXd hcd (hX0 ▸ ha0) hY0
  have hVc : ContinuousOn (prefixCurveV i s x f) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hasDerivWithinAt_pi.mp (hcd t ht) (1 : Fin 2)).continuousWithinAt
  have hXc : ContinuousOn (prefixCurveX x f) (Icc (0 : ℝ) 1) :=
    (prefixCurveX_continuous x f).continuousOn
  have hXnz (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : prefixCurveX x f t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hXnorm t))
  have hDc : ContinuousOn (prefixCurveD i s x f) (Icc (0 : ℝ) 1) :=
    (prefixVelocity_continuous i).continuousOn.div hVc hVn
  have hEc : ContinuousOn (fun t => prefixVelocity i t *
      (-2 * prefixCurveV i s x f t / prefixCurveX x f t +
        (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) :=
    (prefixVelocity_continuous i).continuousOn.mul
      (((continuousOn_const.mul hVc).div hXc hXnz).add
        (continuousOn_const.div (hXc.pow 4) (fun t ht => pow_ne_zero 4 (hXnz t ht))))
  have hSc : ContinuousOn (prefixCurveS s x f) (Icc (0 : ℝ) 1) :=
    fun t ht => (hSd t ht).continuousWithinAt
  have hXI := prefix_integral_of_within _ _ hXc hDc hXd
  have hSI := prefix_integral_of_within _ _ hSc hEc hSd
  refine ⟨f, hfn, hf0, ?_⟩
  intro t ht
  have hm := hmatch t ht
  have hval := congrArg (fun Y : PrefixState => Y 0) hm.2
  have hvel := congrArg (fun Y : PrefixState => Y 1) hm.2
  change actualNativeSolution .upper (prefixCurveX x f t) = prefixCoordinate i t at hval
  change deriv (actualNativeSolution .upper) (prefixCurveX x f t) = prefixCurveV i s x f t at hvel
  have henergy : actualNativeEnergy .upper (prefixCurveX x f t) = prefixCurveS s x f t := by
    unfold actualNativeEnergy nativeEnergy nativeEnergyPolynomial
    rw [hval, hvel]
    have hh := prefixAnchoredRoot_actual_cubic i hx0 hs ht (prefixCurveState f t 1)
    dsimp only [prefixCurveV, prefixCurveS]
    rw [hh]
    unfold nativeCubic
    ring
  have hAn : ‖prefixCurveState f t 0‖ ≤ ‖b‖ + 10000 :=
    (norm_le_pi_norm _ 0).trans ((prefixCurveState_norm f t).trans hfn)
  have hBn : ‖prefixCurveState f t 1‖ ≤ ‖b‖ + 10000 :=
    (norm_le_pi_norm _ 1).trans ((prefixCurveState_norm f t).trans hfn)
  refine ⟨hm.1, hval, hvel, henergy, hvl t ht, ?_, ?_, hXI t ht, hSI t ht⟩
  · simpa only [prefixCurveX, add_sub_cancel_left] using hAn
  · simpa only [prefixCurveS, add_sub_cancel_left, norm_div] using
      div_le_div_of_nonneg_right hBn hxp.le

lemma actual_prefix_piece_end_jet {i : Fin 3} {s x : ℂ} {b : PrefixState} {f : PrefixSpace}
    (hq : IsActualPrefixPiece i s x b f) :
    AnalyticAt ℂ (actualNativeSolution .upper) (x + f ⟨1, by norm_num⟩ 0) ∧
    actualNativeSolution .upper (x + f ⟨1, by norm_num⟩ 0) = prefixCoordinate i 1 ∧
    deriv (actualNativeSolution .upper) (x + f ⟨1, by norm_num⟩ 0) =
      prefixAnchoredRoot (prefixReferenceRoot i s 1) x (f ⟨1, by norm_num⟩ 1) := by
  have hh := hq.2.2 1 (by norm_num)
  simpa only [prefixCurveX, prefixCurveV, prefixCurveState_at f (t := (1 : ℝ)) (by norm_num)] using
    (show AnalyticAt ℂ (actualNativeSolution .upper) (prefixCurveX x f 1) ∧
      actualNativeSolution .upper (prefixCurveX x f 1) = prefixCoordinate i 1 ∧
      deriv (actualNativeSolution .upper) (prefixCurveX x f 1) = prefixCurveV i s x f 1 from
        ⟨hh.1, hh.2.1, hh.2.2.1⟩)

lemma prefix_coordinate_join_zero : prefixCoordinate 0 1 = prefixCoordinate 1 0 :=
  positivePieceCoordinate_join 0
lemma prefix_coordinate_join_one : prefixCoordinate 1 1 = prefixCoordinate 2 0 :=
  positivePieceCoordinate_join 1
lemma prefix_reference_join_zero {s : ℂ} (hs : s ∈ note9FullDomain) :
    prefixReferenceRoot 0 s 1 = prefixReferenceRoot 1 s 0 := positivePieceRoot_join 0 hs
lemma prefix_reference_join_one {s : ℂ} (hs : s ∈ note9FullDomain) :
    prefixReferenceRoot 1 s 1 = prefixReferenceRoot 2 s 0 := positivePieceRoot_join 1 hs

lemma prefix_final_coordinate : prefixCoordinate 2 1 = (1 + I) / 3 := by
  rw [prefixCoordinate_two, sub_self]
  rw [(PainleveNativeNote9Graph.note9Point_endpoints 5 1).1]
  norm_num [PainleveNativeNote9Graph.note9Vertex, PainleveNativeNote9Graph.note9X,
    PainleveNativeNote9Graph.note9Y, PainleveNativeContourVariation.contourWeight_one]
  ring

set_option maxHeartbeats 800000 in
-- The same global x0/s0 scaling is retained at both genuine piece joins.
theorem exists_actual_three_piece_at_entrance : ∃ T : ℝ, 0 < T ∧
    ∀ (s x : ℂ), s ∈ note9FullDomain → ‖s‖ ≤ 1 / 200 → T ≤ ‖x‖ → x.im < -40001 →
      AnalyticAt ℂ (actualNativeSolution .upper) x → actualNativeSolution .upper x = -4 →
      deriv (actualNativeSolution .upper) x = prefixReferenceRoot 0 s 0 →
      ∃ f : Fin 3 → PrefixSpace,
        f 0 ⟨0, by norm_num⟩ = 0 ∧
        f 1 ⟨0, by norm_num⟩ = f 0 ⟨1, by norm_num⟩ ∧
        f 2 ⟨0, by norm_num⟩ = f 1 ⟨1, by norm_num⟩ ∧
        (∀ i, ‖f i‖ ≤ 30000 ∧ IsActualPrefixPiece i s x (f i ⟨0, by norm_num⟩) (f i)) ∧
        actualNativeSolution .upper (prefixCurveX x (f 2) 1) = (1 + I) / 3 := by
  obtain ⟨T, hT, hp⟩ := exists_actual_scaled_prefix_piece
  refine ⟨T, hT, ?_⟩
  intro s x hsH hs hx him ha hh hv
  obtain ⟨f₀, q₀⟩ := hp 0 s x hsH hs hx him 0 (by simp) (by simpa using ha)
    (by simpa [prefixCoordinate_zero] using hh)
    (by simpa only [Pi.zero_apply, add_zero, prefixAnchoredRoot_zero] using hv)
  have hn₀ : ‖f₀‖ ≤ 10000 := by simpa using q₀.1
  let b₁ : PrefixState := f₀ ⟨1, by norm_num⟩
  have hb₁ : ‖b₁‖ ≤ 10000 := (f₀.norm_coe_le_norm _).trans hn₀
  have e₀ := actual_prefix_piece_end_jet q₀
  have hv₁ : deriv (actualNativeSolution .upper) (x + b₁ 0) =
      prefixAnchoredRoot (prefixReferenceRoot 1 s 0) x (b₁ 1) := by
    rw [← prefix_reference_join_zero hsH]
    exact e₀.2.2
  obtain ⟨f₁, q₁⟩ := hp 1 s x hsH hs hx him b₁ (by linarith) e₀.1
    (e₀.2.1.trans prefix_coordinate_join_zero) hv₁
  have hn₁ : ‖f₁‖ ≤ 20000 := by linarith [q₁.1]
  let b₂ : PrefixState := f₁ ⟨1, by norm_num⟩
  have hb₂ : ‖b₂‖ ≤ 20000 := (f₁.norm_coe_le_norm _).trans hn₁
  have e₁ := actual_prefix_piece_end_jet q₁
  have hv₂ : deriv (actualNativeSolution .upper) (x + b₂ 0) =
      prefixAnchoredRoot (prefixReferenceRoot 2 s 0) x (b₂ 1) := by
    rw [← prefix_reference_join_one hsH]
    exact e₁.2.2
  obtain ⟨f₂, q₂⟩ := hp 2 s x hsH hs hx him b₂ hb₂ e₁.1
    (e₁.2.1.trans prefix_coordinate_join_one) hv₂
  have hn₂ : ‖f₂‖ ≤ 30000 := by linarith [q₂.1]
  refine ⟨![f₀, f₁, f₂], q₀.2.1, q₁.2.1, q₂.2.1, ?_, ?_⟩
  · intro i
    fin_cases i
    · change ‖f₀‖ ≤ 30000 ∧ IsActualPrefixPiece 0 s x (f₀ ⟨0, by norm_num⟩) f₀
      refine ⟨by linarith, ?_⟩
      rw [q₀.2.1]
      exact q₀
    · change ‖f₁‖ ≤ 30000 ∧ IsActualPrefixPiece 1 s x (f₁ ⟨0, by norm_num⟩) f₁
      refine ⟨by linarith, ?_⟩
      rw [q₁.2.1]
      exact q₁
    · change ‖f₂‖ ≤ 30000 ∧ IsActualPrefixPiece 2 s x (f₂ ⟨0, by norm_num⟩) f₂
      refine ⟨hn₂, ?_⟩
      rw [q₂.2.1]
      exact q₂
  · exact (q₂.2.2 1 (by norm_num)).2.1.trans prefix_final_coordinate

lemma prefixCurve_displacement_bound {C : ℝ} {f : PrefixSpace} (hf : ‖f‖ ≤ C)
    (s x : ℂ) (t : ℝ) : ‖prefixCurveX x f t - x‖ ≤ C ∧
      ‖prefixCurveS s x f t - s‖ ≤ C / ‖x‖ := by
  have hA : ‖prefixCurveState f t 0‖ ≤ C :=
    (norm_le_pi_norm _ 0).trans ((prefixCurveState_norm f t).trans hf)
  have hB : ‖prefixCurveState f t 1‖ ≤ C :=
    (norm_le_pi_norm _ 1).trans ((prefixCurveState_norm f t).trans hf)
  refine ⟨?_, ?_⟩
  · simpa only [prefixCurveX, add_sub_cancel_left] using hA
  · simpa only [prefixCurveS, add_sub_cancel_left, norm_div] using
      div_le_div_of_nonneg_right hB (norm_nonneg x)

/-- One original-index actual entrance producer supplies every threshold;
no shifted n+N sequence, tracking premise, regularity premise or return input. -/
theorem exists_actual_positive_threepiece_prefix :
    ∃ w x : ℕ → ℂ, ∃ N : ℕ,
      (∀ n, x n = windowPoint n (w n)) ∧ Tendsto w atTop (𝓝 entryCenter) ∧
      Tendsto (fun n => ‖x n‖) atTop atTop ∧
      ∀ n, N ≤ n → ∃ f : Fin 3 → PrefixSpace,
        f 0 ⟨0, by norm_num⟩ = 0 ∧
        f 1 ⟨0, by norm_num⟩ = f 0 ⟨1, by norm_num⟩ ∧
        f 2 ⟨0, by norm_num⟩ = f 1 ⟨1, by norm_num⟩ ∧
        (∀ i, ‖f i‖ ≤ 30000 ∧ IsActualPrefixPiece i (actualNativeEnergy .upper (x n)) (x n)
          (f i ⟨0, by norm_num⟩) (f i)) ∧
        actualNativeSolution .upper (prefixCurveX (x n) (f 2) 1) = (1 + I) / 3 ∧
        ∀ i t, t ∈ Icc (0 : ℝ) 1 →
          ‖prefixCurveX (x n) (f i) t - x n‖ ≤ 30000 ∧
          ‖prefixCurveS (actualNativeEnergy .upper (x n)) (x n) (f i) t -
            actualNativeEnergy .upper (x n)‖ ≤ 30000 / ‖x n‖ := by
  obtain ⟨T, _hT, htriple⟩ := exists_actual_three_piece_at_entrance
  obtain ⟨w, x, N₀, hx, hw, hnorm, hs0, hdata⟩ := exists_actual_positive_prefix_initial_data
  have hsSmall : ∀ᶠ n in atTop, ‖actualNativeEnergy .upper (x n)‖ ≤ 1 / 200 :=
    (hs0.norm.eventually_lt_const (by norm_num : ‖(0 : ℂ)‖ < 1 / 200)).mono (fun _ h => h.le)
  have hclosed : ∀ᶠ n in atTop, w n ∈ closedBall entryCenter 1 :=
    ((Metric.tendsto_nhds.mp hw) 1 (by norm_num)).mono
      (fun _ hn => mem_closedBall.mpr hn.le)
  have hIm : ∀ᶠ n in atTop, (x n).im < -40001 := by
    filter_upwards [hclosed, windowScale_tendsto.eventually_gt_atTop (40002 + ‖entryCenter‖)]
      with n hω hρ
    have hwi : (w n).im ≤ ‖entryCenter‖ + 1 :=
      ((le_abs_self _).trans (Complex.abs_im_le_norm _)).trans (window_closedBall_norm hω)
    have he : (x n).im = -windowScale n + (w n).im := by
      rw [hx n]
      simp [windowPoint, windowScale]
    rw [he]
    linarith
  obtain ⟨N₁, hN₁⟩ := eventually_atTop.mp
    (hsSmall.and ((hnorm.eventually_ge_atTop T).and hIm))
  refine ⟨w, x, max N₀ N₁, hx, hw, hnorm, ?_⟩
  intro n hn
  have hn₀ : N₀ ≤ n := (le_max_left _ _).trans hn
  have hn₁ : N₁ ≤ n := (le_max_right _ _).trans hn
  obtain ⟨ha, hh, hsH, hv, _, _⟩ := hdata n hn₀
  obtain ⟨f, hf₀, hf₁, hf₂, hq, hend⟩ :=
    htriple _ _ hsH (hN₁ n hn₁).1 (hN₁ n hn₁).2.1 (hN₁ n hn₁).2.2 ha hh hv
  refine ⟨f, hf₀, hf₁, hf₂, hq, hend, ?_⟩
  intro i t _ht
  exact prefixCurve_displacement_bound (hq i).1 _ _ t

end WP.Analysis.PainlevePositivePrefix
