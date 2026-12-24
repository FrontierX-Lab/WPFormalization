import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralRegularTraceAssembly
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.MovingPoleDividedDifference

/-! One fixed genuine initial resolvent reference value completes the
relative regularized Green trace with its exact original normalization. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open Set Filter WP.V5.Spectral.ModelZeta
open scoped NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

private theorem edge_factor_initial_analytic_nonzero (s : ℝ≥0) (z : ℂ) (hz : 1 < z.re) :
    AnalyticAt ℂ (sourceEdgeFactor s) z ∧ sourceEdgeFactor s z ≠ 0 := by
  by_cases hs : s = 0
  · have hE : sourceEdgeFactor s = fun _ => (1 : ℂ) := by
      funext q
      simp [sourceEdgeFactor,hs]
    rw [hE]
    exact ⟨analyticAt_const,one_ne_zero⟩
  · have hp : 0 < (s : ℝ) :=
      lt_of_le_of_ne s.property (fun h => hs (Subtype.ext h.symm))
    have hE : sourceEdgeFactor s = waistFactor (s : ℝ) :=
      funext fun q => by simp [sourceEdgeFactor,hs]
    rw [hE]
    have hRe : z ∈ rightHalfPlane 0 := zero_lt_one.trans hz
    exact ⟨((waist_factor_differentiableOn _ hp).analyticOnNhd
      (rightHalfPlane_isOpen _)) z hRe,waist_factor_ne_zero _ hp z hRe⟩

private def initialSmallQuotient (F : NormalSourceFamily) (s : ℝ≥0) (z : ℂ) : ℂ :=
  (actualEulerProduct s z / sourceEdgeFactor s z) / fullSmallSpectralPolynomial F s z

private theorem initialSmallQuotient_analytic_nonzero (F : NormalSourceFamily)
    (s : ℝ≥0) (z : ℂ) (hz : z ∈ rightHalfPlane 1) :
    AnalyticAt ℂ (initialSmallQuotient F s) z ∧ initialSmallQuotient F s z ≠ 0 := by
  obtain ⟨hS,hSN⟩ := edge_factor_initial_analytic_nonzero s z hz
  have hPA := actual_normal_full_small_spectral_polynomial_analytic F s z
  have hPN := actual_normal_full_small_spectral_polynomial_euler_ne_zero F s z hz
  exact ⟨((actual_euler_analytic s z hz).div hS hSN).div hPA hPN,
    div_ne_zero (div_ne_zero (actual_euler_ne_zero s z hz) hSN) hPN⟩

private theorem continuousOn_initialSmallQuotient (F : NormalSourceFamily) :
    ContinuousOn (fun q : ℝ≥0 × ℂ => initialSmallQuotient F q.1 q.2)
      (Prod.snd ⁻¹' rightHalfPlane 1) := by
  unfold initialSmallQuotient
  apply actual_normalized_initial_euler_continuous.div
    (actual_normal_full_small_spectral_polynomial_continuous F).continuousOn
  intro q hq
  exact actual_normal_full_small_spectral_polynomial_euler_ne_zero F q.1 q.2 hq

private theorem logDeriv_initialSmallQuotient_eq_actual (F : NormalSourceFamily)
    (s : ℝ≥0) (w : ℝ) (hw : 1 < w) :
    logDeriv (initialSmallQuotient F s) (w : ℂ) = actualInitialGreenRegularLogTrace F s w := by
  let z := (w : ℂ)
  have hz : z ∈ rightHalfPlane 1 := hw
  obtain ⟨hS,hSN⟩ := edge_factor_initial_analytic_nonzero s z hz
  have hA := (actual_euler_analytic s z hz).div hS hSN
  have hN := div_ne_zero (actual_euler_ne_zero s z hz) hSN
  have hP := actual_normal_full_small_spectral_polynomial_analytic F s z
  have hPN := actual_normal_full_small_spectral_polynomial_euler_ne_zero F s z hz
  change logDeriv (fun u => (actualEulerProduct s / sourceEdgeFactor s) u /
    fullSmallSpectralPolynomial F s u) z = _
  rw [logDeriv_fun_div z hN hPN hA.differentiableAt hP.differentiableAt]
  unfold actualInitialGreenRegularLogTrace
  have h := actual_initial_normalized_logDeriv_eq_hyperbolic_green_mass s w hw
  change logDeriv (actualEulerProduct s / sourceEdgeFactor s) z = _ at h
  rw [h]

private theorem continuous_fixed_logDeriv_of_analytic_family
    (V : Set ℂ) (hV : IsOpen V) (E : ℝ≥0 → ℂ → ℂ)
    (hC : ContinuousOn (fun q : ℝ≥0 × ℂ => E q.1 q.2) (Prod.snd ⁻¹' V))
    (hA : ∀ s, AnalyticOnNhd ℂ (E s) V) (w : V) (hNZ : ∀ s, E s w.val ≠ 0) :
    Continuous (fun s => logDeriv (E s) w.val) := by
  let j (s : ℝ≥0) : ℝ≥0 × V := (s,w)
  have hj : Continuous j := continuous_id.prodMk continuous_const
  have hD : Continuous (fun p : ℝ≥0 × V => deriv (E p.1) p.2.val) :=
    continuous_local_holomorphic_parameter_derivative V hV E hC hA
  have hVal : Continuous (fun s : ℝ≥0 => E s w.val) :=
    hC.comp_continuous (continuous_id.prodMk continuous_const) (fun _ => w.property)
  change Continuous (fun s : ℝ≥0 => deriv (E s) w.val / E s w.val)
  exact (hD.comp hj).div hVal hNZ

/-- The reference value of the original normalized Green logarithmic trace
is continuous in the whole nonnegative waist parameter. -/
theorem continuous_actual_green_regular_log_trace_reference (F : NormalSourceFamily)
    (w : ℝ) (hw : 1 < w) : Continuous (fun s => actualInitialGreenRegularLogTrace F s w) := by
  let w₀ : rightHalfPlane 1 := ⟨(w : ℂ),hw⟩
  have h : Continuous (fun s : ℝ≥0 => logDeriv (initialSmallQuotient F s) w₀.val) :=
    continuous_fixed_logDeriv_of_analytic_family (rightHalfPlane 1) (rightHalfPlane_isOpen 1)
      (initialSmallQuotient F) (continuousOn_initialSmallQuotient F)
      (fun s z hz => (initialSmallQuotient_analytic_nonzero F s z hz).1) w₀
      (fun s => (initialSmallQuotient_analytic_nonzero F s w₀.val w₀.property).2)
  exact h.congr (fun s => logDeriv_initialSmallQuotient_eq_actual F s w hw)

/-- The two frozen targets need the original regularized Green trace
only as a relative difference against one fixed initial real reference. -/
theorem schulze_targets_of_literal_relative_regular_green_trace
    (F : NormalSourceFamily) (w : ℝ) (hw : 1 < w) (R : ℝ≥0 → ℂ → ℂ)
    (hA : ∀ s, AnalyticOnNhd ℂ (R s) (rightHalfPlane (1 / 2)))
    (hC : ContinuousOn (fun p : ℝ≥0 × ℂ => R p.1 p.2)
      {p | p.2 ∈ rightHalfPlane (1 / 2)})
    (hG : ∀ s (r : ℝ), 1 < r → R s (r : ℂ) =
      actualInitialGreenRegularLogTrace F s r / (2 * (r : ℂ) - 1) -
        actualInitialGreenRegularLogTrace F s w / (2 * (w : ℂ) - 1)) :
    JointNormalizedContinuityTarget ∧ FullSmallRegularizationTarget F := by
  let B (s : ℝ≥0) := actualInitialGreenRegularLogTrace F s w / (2 * (w : ℂ) - 1)
  let L (s : ℝ≥0) (z : ℂ) := (2 * z - 1) * (R s z + B s)
  have hB := (continuous_actual_green_regular_log_trace_reference F w hw).div_const
    (2 * (w : ℂ) - 1)
  refine schulze_targets_of_literal_regular_green_trace F L ?_ ?_ ?_
  · intro s z hz
    exact (((analyticAt_const (v := (2 : ℂ))).mul analyticAt_id).sub analyticAt_const).mul
      ((hA s z hz).add analyticAt_const)
  · exact ((continuous_snd.const_mul (2 : ℂ)).sub continuous_const).continuousOn.mul
      (hC.add (hB.comp continuous_fst).continuousOn)
  · intro s r hr
    have hNe : (2 * (r : ℂ) - 1) ≠ 0 := by
      intro he
      have hm := congrArg Complex.re he
      norm_num [Complex.sub_re,Complex.mul_re] at hm
      linarith
    change (2 * (r : ℂ) - 1) * (R s (r : ℂ) + B s) = _
    rw [hG s r hr,sub_add_cancel,mul_comm,div_mul_cancel₀ _ hNe]

private theorem relative_initial_trace_analytic_uniqueness (f g : ℂ → ℂ)
    (hf : AnalyticOnNhd ℂ f (rightHalfPlane (1 / 2)))
    (hg : AnalyticOnNhd ℂ g (rightHalfPlane (1 / 2)))
    (hReal : ∀ r : ℝ, 1 < r → f (r : ℂ) = g (r : ℂ)) :
    EqOn f g (rightHalfPlane (1 / 2)) := by
  have hTwo : (2 : ℂ) ∈ rightHalfPlane (1 / 2) := by change (1 / 2 : ℝ) < 2; norm_num
  apply hf.eqOn_of_preconnected_of_frequently_eq hg
    (convex_halfSpace_re_gt (1 / 2)).isPreconnected hTwo
  have hCast : Tendsto (fun r : ℝ => (r : ℂ)) (𝓝[>] (2 : ℝ)) (𝓝[≠] (2 : ℂ)) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa only [Complex.ofReal_ofNat] using
        (Complex.continuous_ofReal.continuousAt (x := (2 : ℝ))).tendsto.mono_left
        nhdsWithin_le_nhds
    · filter_upwards [self_mem_nhdsWithin] with r hr
      have hr' : (2 : ℝ) < r := hr
      change (r : ℂ) ≠ (2 : ℂ)
      intro he
      exact hr'.ne' (by exact_mod_cast he)
  apply hCast.frequently
  apply Eventually.frequently
  filter_upwards [self_mem_nhdsWithin] with r hr
  exact hReal r ((by norm_num : (1 : ℝ) < 2).trans hr)

set_option maxHeartbeats 800000 in
-- Continuity glues across open waist windows using the same exact real anchor on overlaps.
/-- It suffices to construct the actual relative trace on a waist
neighborhood of each parameter. Different physical localizers glue
by their equality on the original real initial line. -/
theorem schulze_targets_of_local_literal_relative_regular_green_trace
    (F : NormalSourceFamily) (w : ℝ) (hw : 1 < w)
    (hLocal : ∀ s : ℝ≥0, ∃ (U : Set ℝ≥0), IsOpen U ∧ s ∈ U ∧
      ∃ (R : U → ℂ → ℂ),
        (∀ t : U, AnalyticOnNhd ℂ (R t) (rightHalfPlane (1 / 2))) ∧
        Continuous (fun p : U × rightHalfPlane (1 / 2) => R p.1 p.2.val) ∧
        ∀ (t : U) (r : ℝ), 1 < r → R t (r : ℂ) =
          actualInitialGreenRegularLogTrace F t.val r / (2 * (r : ℂ) - 1) -
            actualInitialGreenRegularLogTrace F t.val w / (2 * (w : ℂ) - 1)) :
    JointNormalizedContinuityTarget ∧ FullSmallRegularizationTarget F := by
  classical
  choose U hU hIn R hA hC hG using hLocal
  let S := rightHalfPlane (1 / 2)
  let L (s : ℝ≥0) := R s ⟨s,hIn s⟩
  have hMatch (s t : ℝ≥0) (ht : t ∈ U s) : EqOn (R s ⟨t,ht⟩) (L t) S :=
    relative_initial_trace_analytic_uniqueness _ _ (hA s ⟨t,ht⟩) (hA t ⟨t,hIn t⟩)
      (fun r hr => (hG s ⟨t,ht⟩ r hr).trans (hG t ⟨t,hIn t⟩ r hr).symm)
  have hGlob : Continuous (fun p : ℝ≥0 × S => L p.1 p.2.val) := by
    apply continuous_iff_continuousAt.mpr
    intro p
    let W : Set (ℝ≥0 × S) := Prod.fst ⁻¹' U p.1
    have hW : IsOpen W := (hU p.1).preimage continuous_fst
    have hp : p ∈ W := hIn p.1
    suffices h : ContinuousOn (fun q : ℝ≥0 × S => L q.1 q.2.val) W from
      (h p hp).continuousAt (hW.mem_nhds hp)
    rw [continuousOn_iff_continuous_domRestrict]
    let j (q : W) : U p.1 × S := (⟨q.val.1,q.property⟩,q.val.2)
    have hj : Continuous j :=
      ((continuous_fst.comp continuous_subtype_val).subtype_mk (fun q => q.property)).prodMk
        (continuous_snd.comp continuous_subtype_val)
    apply ((hC p.1).comp hj).congr
    intro q
    exact hMatch p.1 q.val.1 q.property q.val.2.property
  apply schulze_targets_of_literal_relative_regular_green_trace F w hw L
    (fun s => hA s ⟨s,hIn s⟩) _ (fun s => hG s ⟨s,hIn s⟩)
  rw [continuousOn_iff_continuous_domRestrict]
  let j (p : {p : ℝ≥0 × ℂ | p.2 ∈ S}) : ℝ≥0 × S := (p.val.1,⟨p.val.2,p.property⟩)
  have hj : Continuous j := (continuous_fst.comp continuous_subtype_val).prodMk
    ((continuous_snd.comp continuous_subtype_val).subtype_mk (fun p => p.property))
  exact hGlob.comp hj

end WP.V5.Spectral.SchulzeExact
