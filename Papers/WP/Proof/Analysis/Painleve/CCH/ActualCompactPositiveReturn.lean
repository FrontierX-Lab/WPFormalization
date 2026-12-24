import Papers.WP.Proof.Analysis.Painleve.CCH.CompactPositiveLiftVolterra

/-! The compact uniform lift is identified with the same ordinary actual PI solution. -/
noncomputable section
namespace WP.Analysis.PainleveCompactReturn
open Complex Set Filter Metric MeasureTheory
open PainlevePositivePrefix PainlevePositiveSuffix PainleveCriticalSegment
open PainleveNativeElliptic PainleveNote9FullDomain PainleveBorel PainleveNativeEnergy
open PainleveNativeActual
open scoped Topology

def compactCurveV (i : Fin 7) (s x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  prefixAnchoredRoot (positivePieceRoot i s t) x (prefixCurveState f t 1)
def compactCurveD (i : Fin 7) (s x : ℂ) (f : PrefixSpace) (t : ℝ) : ℂ :=
  positivePieceVelocity i t / compactCurveV i s x f t

lemma compactAnchoredRoot_actual_cubic (i : Fin 7) {s x : ℂ}
    (hx : x ≠ 0) (hs : s ∈ note9FullDomain) {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) (B : ℂ) :
    prefixAnchoredRoot (positivePieceRoot i s t) x B ^ 2 =
      nativeCubic (positivePieceCoordinate i t) (s + B / x) := by
  rw [prefixAnchoredRoot_square (positivePieceRoot_ne_zero i hs ht) hx,
    positivePieceRoot_square]
  unfold nativeCubic
  ring

lemma compactCurve_state_derivative (i : Fin 7) (s x : ℂ) (R : ℝ) (hx : x ≠ 0)
    (f : PrefixSpace) (hf : ‖f‖ ≤ R)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (compactBallField (R) i s x (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivWithinAt (prefixCurveState f)
      (prefixScaledField (positivePieceVelocity i t) (positivePieceRoot i s t) x
        (prefixCurveState f t)) (Icc (0 : ℝ) 1) t := by
  have hh := hdf ⟨t, ht⟩
  change HasDerivWithinAt (prefixCurveState f)
    (prefixNormalizedField (positivePieceVelocity i t) (positivePieceRoot i s t) x (f ⟨t, ht⟩))
      (Icc (0 : ℝ) 1) t at hh
  rw [prefixNormalizedField_eq _ _ _ hx, ← prefixCurveState_at f ht] at hh
  exact hh

set_option maxHeartbeats 800000 in
-- Differentiate the same nonvanishing moving cubic to obtain the candidate native velocity.
lemma compactCurve_candidate_system (i : Fin 7) (R : ℝ) {s x : ℂ} (hsH : s ∈ note9FullDomain)
    (hx : x ≠ 0) (f : PrefixSpace) (hf : ‖f‖ ≤ R)
    (hdf : ∀ t : PrefixTime, HasDerivWithinAt (fun u : ℝ => f (prefixProjection u))
      (compactBallField (R) i s x (t, prefixStateLift f hf t)) (Icc (0 : ℝ) 1) t)
    (hcut : ∀ t ∈ Icc (0 : ℝ) 1,
      0 < (1 + prefixCurveState f t 1 / (x * positivePieceRoot i s t ^ 2)).re)
    (hVn : ∀ t ∈ Icc (0 : ℝ) 1, compactCurveV i s x f t ≠ 0) :
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (prefixCurveX x f) (compactCurveD i s x f t)
      (Icc (0 : ℝ) 1) t) ∧
    (∀ t ∈ Icc (0 : ℝ) 1, HasDerivWithinAt (prefixCurveS s x f)
      (positivePieceVelocity i t * (-2 * compactCurveV i s x f t / prefixCurveX x f t +
        (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t) ∧
    ∀ t ∈ Icc (0 : ℝ) 1,
      HasDerivWithinAt (candidatePrefixPathJet (positivePieceCoordinate i) (compactCurveV i s x f))
        (prefixTimedNativeRHS (prefixCurveX x f) (compactCurveD i s x f) t
          (candidatePrefixPathJet (positivePieceCoordinate i) (compactCurveV i s x f) t))
        (Icc (0 : ℝ) 1) t := by
  have hdstate (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    compactCurve_state_derivative i s x R hx f hf hdf ht
  have hX (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivWithinAt (prefixCurveX x f) (compactCurveD i s x f t) (Icc (0 : ℝ) 1) t := by
    have hd := (hasDerivWithinAt_pi.mp (hdstate t ht) (0 : Fin 2)).const_add x
    exact hd
  have hS (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : HasDerivWithinAt (prefixCurveS s x f)
      (positivePieceVelocity i t * (-2 * compactCurveV i s x f t / prefixCurveX x f t +
        (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t := by
    have hd := ((hasDerivWithinAt_pi.mp (hdstate t ht) (1 : Fin 2)).div_const x).const_add s
    convert hd using 1
    · rfl
    · exact (prefixScaledField_energy hx (prefixCurveState f t)).symm
  refine ⟨hX, hS, ?_⟩
  intro t ht
  have hrD := positiveRoot_time_differentiable i hsH ht
  have hrn : positivePieceRoot i s t ≠ 0 := positivePieceRoot_ne_zero i hsH ht
  have hBdiff : DifferentiableWithinAt ℝ (fun u => prefixCurveState f u 1)
      (Icc (0 : ℝ) 1) t := (hasDerivWithinAt_pi.mp (hdstate t ht) 1).differentiableWithinAt
  have hQdiff : DifferentiableWithinAt ℝ
      (fun u => 1 + prefixCurveState f u 1 / (x * positivePieceRoot i s u ^ 2))
      (Icc (0 : ℝ) 1) t := (differentiableWithinAt_const (1 : ℂ)).add
        (hBdiff.div ((differentiableWithinAt_const x).mul (hrD.differentiableWithinAt.pow 2))
          (mul_ne_zero hx (pow_ne_zero 2 hrn)))
  have hVdiff : DifferentiableWithinAt ℝ (compactCurveV i s x f) (Icc (0 : ℝ) 1) t :=
    hrD.differentiableWithinAt.mul (((Complex.differentiableAt_sqrt
      (Or.inl (hcut t ht))).restrictScalars ℝ).comp_differentiableWithinAt t hQdiff)
  have hv := hVdiff.hasDerivWithinAt
  have hγ := (positivePieceCoordinate_hasDerivAt i t).hasDerivWithinAt (s := Icc (0 : ℝ) 1)
  have hsq (u : ℝ) (hu : u ∈ Icc (0 : ℝ) 1) :
      compactCurveV i s x f u ^ 2 = prefixCurveS s x f u + positivePieceCoordinate i u ^ 2 +
        positivePieceCoordinate i u ^ 3 / 3 := by
    have hh := compactAnchoredRoot_actual_cubic i hx hsH hu (prefixCurveState f u 1)
    dsimp only [compactCurveV, prefixCurveS]
    rw [hh]
    unfold nativeCubic
    ring
  have hcubic := (((hS t ht).add (hγ.pow 2)).add ((hγ.pow 3).div_const 3)).congr_of_mem
    (fun u hu => hsq u hu) ht
  have heq := (uniqueDiffOn_Icc_zero_one t ht).eq_deriv (Icc (0 : ℝ) 1) (hv.pow 2) hcubic
  have hvel : derivWithin (compactCurveV i s x f) (Icc (0 : ℝ) 1) t =
      compactCurveD i s x f t * (positivePieceCoordinate i t + positivePieceCoordinate i t ^ 2 / 2 -
        compactCurveV i s x f t / prefixCurveX x f t +
          (392 / 625 : ℂ) / prefixCurveX x f t ^ 4) := by
    apply (mul_left_cancel₀ (hVn t ht))
    have hcancel : compactCurveV i s x f t *
        (positivePieceVelocity i t / compactCurveV i s x f t) = positivePieceVelocity i t := by
      field_simp [hVn t ht]
    change compactCurveV i s x f t * derivWithin (compactCurveV i s x f)
      (Icc (0 : ℝ) 1) t = compactCurveV i s x f t *
        ((positivePieceVelocity i t / compactCurveV i s x f t) * _)
    rw [← mul_assoc, hcancel]
    linear_combination heq / 2
  apply hasDerivWithinAt_pi.mpr
  intro j
  fin_cases j
  · change HasDerivWithinAt (positivePieceCoordinate i)
      (compactCurveD i s x f t * compactCurveV i s x f t) (Icc (0 : ℝ) 1) t
    convert hγ using 1
    unfold compactCurveD
    field_simp [hVn t ht]
  · change HasDerivWithinAt (compactCurveV i s x f)
      (compactCurveD i s x f t *
        (positivePieceCoordinate i t + positivePieceCoordinate i t ^ 2 / 2 -
        compactCurveV i s x f t / prefixCurveX x f t +
          (392 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) t
    rwa [hvel] at hv

def IsActualCompactPiece (a M : ℝ) (i : Fin 7) (s x : ℂ)
    (b : PrefixState) (f : PrefixSpace) : Prop :=
  ‖f‖ ≤ ‖b‖ + M ∧ f ⟨0, by norm_num⟩ = b ∧
  (∀ t : PrefixTime, f t = b + ∫ u : ℝ in (0 : ℝ)..(t : ℝ),
    prefixNormalizedField (positivePieceVelocity i (prefixProjection u))
      (positivePieceRoot i s (prefixProjection u)) x (prefixCurveState f u)) ∧
  ∀ t ∈ Icc (0 : ℝ) 1,
    AnalyticAt ℂ (actualNativeSolution .upper) (prefixCurveX x f t) ∧
    actualNativeSolution .upper (prefixCurveX x f t) = positivePieceCoordinate i t ∧
    deriv (actualNativeSolution .upper) (prefixCurveX x f t) = compactCurveV i s x f t ∧
    actualNativeEnergy .upper (prefixCurveX x f t) = prefixCurveS s x f t ∧
    a / 2 ≤ ‖compactCurveV i s x f t‖ ∧
    ‖prefixCurveX x f t - x‖ ≤ ‖b‖ + M ∧
    ‖prefixCurveS s x f t - s‖ ≤ (‖b‖ + M) / ‖x‖ ∧
    prefixCurveX x f t = prefixCurveX x f 0 +
      ∫ u : ℝ in (0 : ℝ)..t, compactCurveD i s x f u ∧
    prefixCurveS s x f t = prefixCurveS s x f 0 +
      ∫ u : ℝ in (0 : ℝ)..t, positivePieceVelocity i u *
        (-2 * compactCurveV i s x f u / prefixCurveX x f u +
          (784 / 625 : ℂ) / prefixCurveX x f u ^ 4)

set_option maxHeartbeats 800000 in
-- A complete Banach flow supplies every candidate and no-pole input.
theorem exists_actual_compact_piece (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ a M R T : ℝ,
    0 < a ∧ a ≤ 1 ∧ 0 < M ∧ R = 8 * M ∧ 0 < T ∧
    ∀ (i : Fin 7) (s x : ℂ), s ∈ K → T ≤ ‖x‖ → x.im < -(R + 1) →
      ∀ b : PrefixState, ‖b‖ + M ≤ R →
      AnalyticAt ℂ (actualNativeSolution .upper) (x + b 0) →
      actualNativeSolution .upper (x + b 0) = positivePieceCoordinate i 0 →
      deriv (actualNativeSolution .upper) (x + b 0) =
        prefixAnchoredRoot (positivePieceRoot i s 0) x (b 1) →
      ∃ f : PrefixSpace, IsActualCompactPiece a M i s x b f := by
  obtain ⟨a, M, R, T, ha, ha1, _hMdef, hM, hR, hT, _hgap, hfield⟩ := exists_compact_field K hK hsub
  refine ⟨a, M, R, T, ha, ha1, hM, hR, hT, ?_⟩
  intro i s x hs hx him b hb ha0 hh0 hv0
  obtain ⟨_, hρ, hF, hbound, hLip, htube⟩ := hfield i s x hs hx
  have hsH := compactReturnDomain_subset (hsub hs)
  have hRn : 0 ≤ R := by rw [hR]; positivity
  have hxp : 0 < ‖x‖ := by linarith
  have hx0 : x ≠ 0 := norm_pos_iff.mp hxp
  obtain ⟨f, hf, hfn, hf0, _hint, hdf⟩ := exists_prefix_piece_flow
    (compactBallField R i s x) hF hM.le hbound hLip b hb
  have hstate (t : ℝ) (j : Fin 2) : ‖prefixCurveState f t j‖ ≤ R :=
    (norm_le_pi_norm _ j).trans ((prefixCurveState_norm f t).trans hf)
  have htube' (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :=
    htube ⟨t, ht⟩ (prefixStateLift f hf ⟨t, ht⟩)
  have hvl (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : a / 2 ≤ ‖compactCurveV i s x f t‖ := by
    have hh := (htube' t ht).1
    simpa only [compactCurveV, prefixStateLift, prefixCurveState_at f ht] using hh
  have hvu (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖compactCurveV i s x f t‖ ≤ 40 := by
    have hh := (htube' t ht).2.1
    simpa only [compactCurveV, prefixStateLift, prefixCurveState_at f ht] using hh
  have hVn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : compactCurveV i s x f t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by positivity) (hvl t ht))
  have hcut (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      0 < (1 + prefixCurveState f t 1 / (x * positivePieceRoot i s t ^ 2)).re := by
    have hq : ‖prefixCurveState f t 1 / (x * positivePieceRoot i s t ^ 2)‖ ≤ 1 / 4 := by
      simpa only [prefixStateLift, prefixCurveState_at f ht] using (htube' t ht).2.2
    have hh := (abs_le.mp (Complex.abs_re_le_norm
      (prefixCurveState f t 1 / (x * positivePieceRoot i s t ^ 2)))).1
    simp only [Complex.add_re, Complex.one_re]
    linarith
  obtain ⟨hXd, hSd, hcd⟩ := compactCurve_candidate_system i R hsH hx0 f hf hdf hcut hVn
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
  have hDn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) : ‖compactCurveD i s x f t‖ ≤ 60 / a := by
    rw [compactCurveD, norm_div]
    apply (div_le_iff₀ (norm_pos_iff.mpr (hVn t ht))).mpr
    have hh := mul_le_mul_of_nonneg_left (hvl t ht) (show 0 ≤ 60 / a by positivity)
    have he : (60 / a) * (a / 2) = 30 := by field_simp; norm_num
    rw [he] at hh
    linarith [seven_velocity_norm i t]
  have hcn (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      ‖candidatePrefixPathJet (positivePieceCoordinate i) (compactCurveV i s x f) t‖ ≤ 40 := by
    apply (pi_norm_le_iff_of_nonneg (by norm_num)).mpr
    intro j
    fin_cases j
    · change ‖positivePieceCoordinate i t‖ ≤ 40
      linarith [positiveCoordinate_norm i ht]
    · exact hvu t ht
  have hc : ContinuousOn (candidatePrefixPathJet 
        (positivePieceCoordinate i) (compactCurveV i s x f))
      (Icc (0 : ℝ) 1) := fun t ht => (hcd t ht).continuousWithinAt
  have hzero : prefixCurveState f 0 = b := by rw [prefixCurveState_at f (by norm_num), hf0]
  have hX0 : prefixCurveX x f 0 = x + b 0 := by dsimp only [prefixCurveX]; rw [hzero]
  have hY0 : actualPrefixPathJet (prefixCurveX x f) 0 =
      candidatePrefixPathJet (positivePieceCoordinate i) (compactCurveV i s x f) 0 := by
    ext j
    fin_cases j
    · change actualNativeSolution .upper (prefixCurveX x f 0) = positivePieceCoordinate i 0
      rwa [hX0]
    · change deriv (actualNativeSolution .upper) (prefixCurveX x f 0) = compactCurveV i s x f 0
      dsimp only [compactCurveV]
      rw [hX0, hzero]
      exact hv0
  have hmatch := actual_upper_identify_continuous_path_finite
    (prefixCurveX x f) (compactCurveD i s x f)
    (positivePieceCoordinate i) (compactCurveV i s x f) (by positivity : (0 : ℝ) ≤ 60 / a)
    (prefixCurveX_continuous x f) hc
    (fun t _ => hslit t) (fun t _ => hXnorm t) hDn
    (fun t ht => positiveCoordinate_norm i ht) hcn hXd hcd (hX0 ▸ ha0) hY0
  have hVc : ContinuousOn (compactCurveV i s x f) (Icc (0 : ℝ) 1) := by
    intro t ht
    exact (hasDerivWithinAt_pi.mp (hcd t ht) (1 : Fin 2)).continuousWithinAt
  have hXc : ContinuousOn (prefixCurveX x f) (Icc (0 : ℝ) 1) :=
    (prefixCurveX_continuous x f).continuousOn
  have hXnz (t : ℝ) (_ht : t ∈ Icc (0 : ℝ) 1) : prefixCurveX x f t ≠ 0 :=
    norm_pos_iff.mp (lt_of_lt_of_le (by norm_num) (hXnorm t))
  have hDc : ContinuousOn (compactCurveD i s x f) (Icc (0 : ℝ) 1) :=
    (seven_velocity_continuous i).continuousOn.div hVc hVn
  have hEc : ContinuousOn (fun t => positivePieceVelocity i t *
      (-2 * compactCurveV i s x f t / prefixCurveX x f t +
        (784 / 625 : ℂ) / prefixCurveX x f t ^ 4)) (Icc (0 : ℝ) 1) :=
    (seven_velocity_continuous i).continuousOn.mul
      (((continuousOn_const.mul hVc).div hXc hXnz).add
        (continuousOn_const.div (hXc.pow 4) (fun t ht => pow_ne_zero 4 (hXnz t ht))))
  have hSc : ContinuousOn (prefixCurveS s x f) (Icc (0 : ℝ) 1) :=
    fun t ht => (hSd t ht).continuousWithinAt
  have hXI := prefix_integral_of_within _ _ hXc hDc hXd
  have hSI := prefix_integral_of_within _ _ hSc hEc hSd
  refine ⟨f, hfn, hf0, ?_, ?_⟩
  · intro t
    exact _hint t
  intro t ht
  have hm := hmatch t ht
  have hval := congrArg (fun Y : PrefixState => Y 0) hm.2
  have hvel := congrArg (fun Y : PrefixState => Y 1) hm.2
  change actualNativeSolution .upper (prefixCurveX x f t) = positivePieceCoordinate i t at hval
  change deriv (actualNativeSolution .upper) (prefixCurveX x f t) = compactCurveV i s x f t at hvel
  have henergy : actualNativeEnergy .upper (prefixCurveX x f t) = prefixCurveS s x f t := by
    unfold actualNativeEnergy nativeEnergy nativeEnergyPolynomial
    rw [hval, hvel]
    have hh := compactAnchoredRoot_actual_cubic i hx0 hsH ht (prefixCurveState f t 1)
    dsimp only [compactCurveV, prefixCurveS]
    rw [hh]
    unfold nativeCubic
    ring
  have hAn : ‖prefixCurveState f t 0‖ ≤ ‖b‖ + M :=
    (norm_le_pi_norm _ 0).trans ((prefixCurveState_norm f t).trans hfn)
  have hBn : ‖prefixCurveState f t 1‖ ≤ ‖b‖ + M :=
    (norm_le_pi_norm _ 1).trans ((prefixCurveState_norm f t).trans hfn)
  refine ⟨hm.1, hval, hvel, henergy, hvl t ht, ?_, ?_, hXI t ht, hSI t ht⟩
  · simpa only [prefixCurveX, add_sub_cancel_left] using hAn
  · simpa only [prefixCurveS, add_sub_cancel_left, norm_div] using
      div_le_div_of_nonneg_right hBn hxp.le


lemma actual_compact_piece_end {a M : ℝ} {i : Fin 7} {s x : ℂ}
    {b : PrefixState} {f : PrefixSpace} (hf : IsActualCompactPiece a M i s x b f) :
    AnalyticAt ℂ (actualNativeSolution .upper) (x + f ⟨1, by norm_num⟩ 0) ∧
    actualNativeSolution .upper (x + f ⟨1, by norm_num⟩ 0) = positivePieceCoordinate i 1 ∧
    deriv (actualNativeSolution .upper) (x + f ⟨1, by norm_num⟩ 0) =
      prefixAnchoredRoot (positivePieceRoot i s 1) x (f ⟨1, by norm_num⟩ 1) := by
  have hh := hf.2.2.2 1 (by norm_num)
  simpa only [prefixCurveX, compactCurveV, prefixCurveState_at f (t := 1) (by norm_num)] using
    And.intro hh.1 (And.intro hh.2.1 hh.2.2.1)

def IsActualCompactCycle (a M : ℝ) (s x : ℂ) (f : Fin 7 → PrefixSpace) : Prop :=
  f 0 ⟨0, by norm_num⟩ = 0 ∧
  (∀ i : Fin 6, f i.succ ⟨0, by norm_num⟩ = f i.castSucc ⟨1, by norm_num⟩) ∧
  ∀ i, ‖f i‖ ≤ 7 * M ∧ IsActualCompactPiece a M i s x (f i ⟨0, by norm_num⟩) (f i)

set_option maxHeartbeats 800000 in
-- Every join uses the same x,s scaling, without resetting the energy.
theorem exists_actual_compact_cycle (K : Set ℂ) (hK : IsCompact K)
    (hsub : K ⊆ compactReturnDomain) : ∃ a M R T : ℝ,
    0 < a ∧ a ≤ 1 ∧ 0 < M ∧ R = 8 * M ∧ 0 < T ∧
    ∀ s x : ℂ, s ∈ K → T ≤ ‖x‖ → x.im < -(R + 1) →
      AnalyticAt ℂ (actualNativeSolution .upper) x → actualNativeSolution .upper x = -4 →
      deriv (actualNativeSolution .upper) x = positivePieceRoot 0 s 0 →
      ∃ f : Fin 7 → PrefixSpace, IsActualCompactCycle a M s x f := by
  obtain ⟨a, M, R, T, ha, ha1, hM, hR, hT, hpiece⟩ := exists_actual_compact_piece K hK hsub
  refine ⟨a, M, R, T, ha, ha1, hM, hR, hT, ?_⟩
  intro s x hs hx him ha0 hh0 hv0
  have hsH := compactReturnDomain_subset (hsub hs)
  have hbase : actualNativeSolution .upper (x + (0 : PrefixState) 0) =
      positivePieceCoordinate 0 0 := by simpa [positive_base_coordinate] using hh0
  have hvbase : deriv (actualNativeSolution .upper) (x + (0 : PrefixState) 0) =
      prefixAnchoredRoot (positivePieceRoot 0 s 0) x ((0 : PrefixState) 1) := by
    simpa [prefixAnchoredRoot, prefixRootFactor] using hv0
  obtain ⟨f₀, hf₀⟩ := hpiece 0 s x hs hx him 0 (by simp; linarith) (by simpa using ha0)
    hbase hvbase
  have hn₀ : ‖f₀‖ ≤ M := by simpa using hf₀.1
  let b₁ : PrefixState := f₀ ⟨1, by norm_num⟩
  have hb₁ : ‖b₁‖ ≤ 1 * M := (f₀.norm_coe_le_norm _).trans (by nlinarith [hn₀])
  have he₀ := actual_compact_piece_end hf₀
  have hv₁ : deriv (actualNativeSolution .upper) (x + b₁ 0) =
      prefixAnchoredRoot (positivePieceRoot 1 s 0) x (b₁ 1) := by
    rw [← (show positivePieceRoot 0 s 1 = positivePieceRoot 1 s 0 from
      positivePieceRoot_join 0 hsH)]
    exact he₀.2.2
  obtain ⟨f₁, hf₁⟩ := hpiece 1 s x hs hx him b₁ (by rw [hR]; linarith) he₀.1
    (he₀.2.1.trans (positivePieceCoordinate_join 0)) hv₁
  have hn₁ : ‖f₁‖ ≤ 2 * M := by linarith [hf₁.1]
  let b₂ : PrefixState := f₁ ⟨1, by norm_num⟩
  have hb₂ : ‖b₂‖ ≤ 2 * M := (f₁.norm_coe_le_norm _).trans (by nlinarith [hn₁])
  have he₁ := actual_compact_piece_end hf₁
  have hv₂ : deriv (actualNativeSolution .upper) (x + b₂ 0) =
      prefixAnchoredRoot (positivePieceRoot 2 s 0) x (b₂ 1) := by
    rw [← (show positivePieceRoot 1 s 1 = positivePieceRoot 2 s 0 from
      positivePieceRoot_join 1 hsH)]
    exact he₁.2.2
  obtain ⟨f₂, hf₂⟩ := hpiece 2 s x hs hx him b₂ (by rw [hR]; linarith) he₁.1
    (he₁.2.1.trans (positivePieceCoordinate_join 1)) hv₂
  have hn₂ : ‖f₂‖ ≤ 3 * M := by linarith [hf₂.1]
  let b₃ : PrefixState := f₂ ⟨1, by norm_num⟩
  have hb₃ : ‖b₃‖ ≤ 3 * M := (f₂.norm_coe_le_norm _).trans (by nlinarith [hn₂])
  have he₂ := actual_compact_piece_end hf₂
  have hv₃ : deriv (actualNativeSolution .upper) (x + b₃ 0) =
      prefixAnchoredRoot (positivePieceRoot 3 s 0) x (b₃ 1) := by
    rw [← (show positivePieceRoot 2 s 1 = positivePieceRoot 3 s 0 from
      positivePieceRoot_join 2 hsH)]
    exact he₂.2.2
  obtain ⟨f₃, hf₃⟩ := hpiece 3 s x hs hx him b₃ (by rw [hR]; linarith) he₂.1
    (he₂.2.1.trans (positivePieceCoordinate_join 2)) hv₃
  have hn₃ : ‖f₃‖ ≤ 4 * M := by linarith [hf₃.1]
  let b₄ : PrefixState := f₃ ⟨1, by norm_num⟩
  have hb₄ : ‖b₄‖ ≤ 4 * M := (f₃.norm_coe_le_norm _).trans (by nlinarith [hn₃])
  have he₃ := actual_compact_piece_end hf₃
  have hv₄ : deriv (actualNativeSolution .upper) (x + b₄ 0) =
      prefixAnchoredRoot (positivePieceRoot 4 s 0) x (b₄ 1) := by
    rw [← (show positivePieceRoot 3 s 1 = positivePieceRoot 4 s 0 from
      positivePieceRoot_join 3 hsH)]
    exact he₃.2.2
  obtain ⟨f₄, hf₄⟩ := hpiece 4 s x hs hx him b₄ (by rw [hR]; linarith) he₃.1
    (he₃.2.1.trans (positivePieceCoordinate_join 3)) hv₄
  have hn₄ : ‖f₄‖ ≤ 5 * M := by linarith [hf₄.1]
  let b₅ : PrefixState := f₄ ⟨1, by norm_num⟩
  have hb₅ : ‖b₅‖ ≤ 5 * M := (f₄.norm_coe_le_norm _).trans (by nlinarith [hn₄])
  have he₄ := actual_compact_piece_end hf₄
  have hv₅ : deriv (actualNativeSolution .upper) (x + b₅ 0) =
      prefixAnchoredRoot (positivePieceRoot 5 s 0) x (b₅ 1) := by
    rw [← (show positivePieceRoot 4 s 1 = positivePieceRoot 5 s 0 from
      positivePieceRoot_join 4 hsH)]
    exact he₄.2.2
  obtain ⟨f₅, hf₅⟩ := hpiece 5 s x hs hx him b₅ (by rw [hR]; linarith) he₄.1
    (he₄.2.1.trans (positivePieceCoordinate_join 4)) hv₅
  have hn₅ : ‖f₅‖ ≤ 6 * M := by linarith [hf₅.1]
  let b₆ : PrefixState := f₅ ⟨1, by norm_num⟩
  have hb₆ : ‖b₆‖ ≤ 6 * M := (f₅.norm_coe_le_norm _).trans (by nlinarith [hn₅])
  have he₅ := actual_compact_piece_end hf₅
  have hv₆ : deriv (actualNativeSolution .upper) (x + b₆ 0) =
      prefixAnchoredRoot (positivePieceRoot 6 s 0) x (b₆ 1) := by
    rw [← (show positivePieceRoot 5 s 1 = positivePieceRoot 6 s 0 from
      positivePieceRoot_join 5 hsH)]
    exact he₅.2.2
  obtain ⟨f₆, hf₆⟩ := hpiece 6 s x hs hx him b₆ (by rw [hR]; linarith) he₅.1
    (he₅.2.1.trans (positivePieceCoordinate_join 5)) hv₆
  have hn₆ : ‖f₆‖ ≤ 7 * M := by linarith [hf₆.1]
  refine ⟨![f₀, f₁, f₂, f₃, f₄, f₅, f₆], hf₀.2.1, ?_, ?_⟩
  · intro i
    fin_cases i
    · exact hf₁.2.1
    · exact hf₂.2.1
    · exact hf₃.2.1
    · exact hf₄.2.1
    · exact hf₅.2.1
    · exact hf₆.2.1
  · intro i
    fin_cases i
    · change ‖f₀‖ ≤ 7 * M ∧
        IsActualCompactPiece a M 0 s x (f₀ ⟨0, by norm_num⟩) f₀
      rw [hf₀.2.1]
      exact ⟨by linarith [hn₀], hf₀⟩
    · change ‖f₁‖ ≤ 7 * M ∧
        IsActualCompactPiece a M 1 s x (f₁ ⟨0, by norm_num⟩) f₁
      rw [hf₁.2.1]
      exact ⟨by linarith [hn₁], hf₁⟩
    · change ‖f₂‖ ≤ 7 * M ∧
        IsActualCompactPiece a M 2 s x (f₂ ⟨0, by norm_num⟩) f₂
      rw [hf₂.2.1]
      exact ⟨by linarith [hn₂], hf₂⟩
    · change ‖f₃‖ ≤ 7 * M ∧
        IsActualCompactPiece a M 3 s x (f₃ ⟨0, by norm_num⟩) f₃
      rw [hf₃.2.1]
      exact ⟨by linarith [hn₃], hf₃⟩
    · change ‖f₄‖ ≤ 7 * M ∧
        IsActualCompactPiece a M 4 s x (f₄ ⟨0, by norm_num⟩) f₄
      rw [hf₄.2.1]
      exact ⟨by linarith [hn₄], hf₄⟩
    · change ‖f₅‖ ≤ 7 * M ∧
        IsActualCompactPiece a M 5 s x (f₅ ⟨0, by norm_num⟩) f₅
      rw [hf₅.2.1]
      exact ⟨by linarith [hn₅], hf₅⟩
    · change ‖f₆‖ ≤ 7 * M ∧
        IsActualCompactPiece a M 6 s x (f₆ ⟨0, by norm_num⟩) f₆
      rw [hf₆.2.1]
      exact ⟨by linarith [hn₆], hf₆⟩

lemma compact_cycle_base {a M : ℝ} {s x : ℂ} {f : Fin 7 → PrefixSpace}
    (hf : IsActualCompactCycle a M s x f) :
    prefixCurveX x (f 0) 0 = x ∧ prefixCurveS s x (f 0) 0 = s := by
  simp only [prefixCurveX, prefixCurveS, prefixCurveState_at _ (t := 0) (by norm_num), hf.1,
    Pi.zero_apply, add_zero, zero_div, and_self]

lemma compact_cycle_join {a M : ℝ} {s x : ℂ} {f : Fin 7 → PrefixSpace}
    (hf : IsActualCompactCycle a M s x f) (i : Fin 6) :
    prefixCurveX x (f i.castSucc) 1 = prefixCurveX x (f i.succ) 0 ∧
    prefixCurveS s x (f i.castSucc) 1 = prefixCurveS s x (f i.succ) 0 ∧
    compactCurveV i.castSucc s x (f i.castSucc) 1 = compactCurveV i.succ s x (f i.succ) 0 := by
  have hX : prefixCurveX x (f i.castSucc) 1 = prefixCurveX x (f i.succ) 0 := by
    simp only [prefixCurveX, prefixCurveState_at _ (t := 0) (by norm_num),
      prefixCurveState_at _ (t := 1) (by norm_num), hf.2.1 i]
  have h0 := (hf.2.2 i.castSucc).2.2.2.2 1 (by norm_num)
  have h1 := (hf.2.2 i.succ).2.2.2.2 0 (by norm_num)
  refine ⟨hX, ?_, ?_⟩
  · rw [← h0.2.2.2.1, ← h1.2.2.2.1, hX]
  · rw [← h0.2.2.1, ← h1.2.2.1, hX]

lemma compact_cycle_endpoint {a M : ℝ} {s x : ℂ} {f : Fin 7 → PrefixSpace}
    (hf : IsActualCompactCycle a M s x f) :
    AnalyticAt ℂ (actualNativeSolution .upper) (prefixCurveX x (f 6) 1) ∧
    actualNativeSolution .upper (prefixCurveX x (f 6) 1) = -4 ∧
    actualNativeEnergy .upper (prefixCurveX x (f 6) 1) = prefixCurveS s x (f 6) 1 := by
  have hh := (hf.2.2 6).2.2.2.2 1 (by norm_num)
  refine ⟨hh.1, ?_, hh.2.2.2.1⟩
  exact hh.2.1.trans ((positivePieceCoordinate_join 6).trans positive_base_coordinate)

end WP.Analysis.PainleveCompactReturn
