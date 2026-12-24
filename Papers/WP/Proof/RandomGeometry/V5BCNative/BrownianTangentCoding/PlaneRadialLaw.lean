import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianTangentCoding.ScaledPlane
import Mathlib.MeasureTheory.Measure.Portmanteau

/-! The actual radial mass observables on proper nonnegative plane codes.
A scale-invariant path law has no mass on each prescribed positive
sphere, by applying Fubini before using the exact pathwise dilation. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 800000
open Set Metric MeasureTheory Filter WP.V5.MeasuredGeometry
open scoped ENNReal NNReal Topology

namespace WP.V5.Brownian.TangentCoding

private def planeRootDistance (w : NonnegativeProperPlanePaths) (t : ℝ) : ℝ :=
  dist (planeCodeProjection w.val.val.1 w.val.val.2 t)
    (planeCodeProjection w.val.val.1 w.val.val.2 0)

private theorem measurable_planeRootDistance :
    Measurable (Function.uncurry planeRootDistance) := by
  have hpath : Measurable (fun p : NonnegativeProperPlanePaths × ℝ => p.1.val.val) :=
    (measurable_subtype_coe.comp measurable_subtype_coe).comp measurable_fst
  let f (p : NonnegativeProperPlanePaths × ℝ) : MarkedPlanePaths :=
    ((⟨p.1.val.val.1,p.1.property⟩,p.1.val.val.2),p.2,0)
  have hf : Measurable f :=
    (hpath.fst.subtype_mk.prodMk hpath.snd).prodMk (measurable_snd.prodMk measurable_const)
  let g (q : MarkedPlanePaths) : ℝ :=
    (chainEDistance (planeTreeSame q.1.1.val) (planeCost q.1.2) q.2.1 q.2.2).toReal
  have hg : Measurable g := ENNReal.measurable_toReal.comp measurable_marked_plane_chainEDistance
  have he : Function.uncurry planeRootDistance = g ∘ f := funext (fun _ => rfl)
  rw [he]
  exact hg.comp hf

/-- The natural mass of a closed rooted ball on the literal plane code.
The measured carrier is allowed to vary with both paths. -/
def planeClosedBallArea (w : NonnegativeProperPlanePaths) (r : ℝ) : ℝ≥0∞ :=
  (labelledPlane w.val).measure (closedBall (labelledPlane w.val).root r)

/-- The natural mass of the radial sphere on the literal plane code. -/
def planeSphereArea (w : NonnegativeProperPlanePaths) (r : ℝ) : ℝ≥0∞ :=
  (labelledPlane w.val).measure (sphere (labelledPlane w.val).root r)

private theorem planeClosedBallArea_eq (w : NonnegativeProperPlanePaths) (r : ℝ) :
    planeClosedBallArea w r = (volume : Measure ℝ) {t | planeRootDistance w t ≤ r} := by
  change ((volume : Measure ℝ).map (planeCodeProjection w.val.val.1 w.val.val.2)) _ = _
  rw [Measure.map_apply (continuous_planeCodeProjection _ _ w.val.val.2.continuous).measurable
    isClosed_closedBall.measurableSet]
  rfl

private theorem planeSphereArea_eq (w : NonnegativeProperPlanePaths) (r : ℝ) :
    planeSphereArea w r = (volume : Measure ℝ) {t | planeRootDistance w t = r} := by
  change ((volume : Measure ℝ).map (planeCodeProjection w.val.val.1 w.val.val.2)) _ = _
  rw [Measure.map_apply (continuous_planeCodeProjection _ _ w.val.val.2.continuous).measurable
    isClosed_sphere.measurableSet]
  rfl

theorem measurable_planeClosedBallArea :
    Measurable (Function.uncurry planeClosedBallArea) := by
  let A := NonnegativeProperPlanePaths × ℝ
  let f (p : A × ℝ) : NonnegativeProperPlanePaths × ℝ := (p.1.1, p.2)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  have hR : Measurable (fun p : A × ℝ => planeRootDistance p.1.1 p.2) := by
    change Measurable ((Function.uncurry planeRootDistance) ∘ f)
    exact measurable_planeRootDistance.comp hf
  have hSet : MeasurableSet {p : A × ℝ | planeRootDistance p.1.1 p.2 ≤ p.1.2} :=
    measurableSet_le hR measurable_fst.snd
  have hMeasure : Measurable (fun p : A => (volume : Measure ℝ)
      {t | planeRootDistance p.1 t ≤ p.2}) := measurable_measure_prodMk_left (ν := volume) hSet
  have he : Function.uncurry planeClosedBallArea =
      fun p : A => (volume : Measure ℝ) {t | planeRootDistance p.1 t ≤ p.2} :=
    funext (fun p => planeClosedBallArea_eq p.1 p.2)
  rw [he]
  exact hMeasure

theorem measurable_planeSphereArea :
    Measurable (Function.uncurry planeSphereArea) := by
  let A := NonnegativeProperPlanePaths × ℝ
  let f (p : A × ℝ) : NonnegativeProperPlanePaths × ℝ := (p.1.1, p.2)
  have hf : Measurable f := measurable_fst.fst.prodMk measurable_snd
  have hR : Measurable (fun p : A × ℝ => planeRootDistance p.1.1 p.2) := by
    change Measurable ((Function.uncurry planeRootDistance) ∘ f)
    exact measurable_planeRootDistance.comp hf
  have hSet : MeasurableSet {p : A × ℝ | planeRootDistance p.1.1 p.2 = p.1.2} :=
    measurableSet_eq_fun hR measurable_fst.snd
  have hMeasure : Measurable (fun p : A => (volume : Measure ℝ)
      {t | planeRootDistance p.1 t = p.2}) := measurable_measure_prodMk_left (ν := volume) hSet
  have he : Function.uncurry planeSphereArea =
      fun p : A => (volume : Measure ℝ) {t | planeRootDistance p.1 t = p.2} :=
    funext (fun p => planeSphereArea_eq p.1 p.2)
  rw [he]
  exact hMeasure

/-- On every proper nonnegative plane code, only countably many radii
carry positive sphere mass. -/
theorem countable_planeSphereArea_ne_zero (w : NonnegativeProperPlanePaths) :
    {r : ℝ | planeSphereArea w r ≠ 0}.Countable := by
  have hd : Measurable (planeRootDistance w) :=
    Measurable.of_uncurry_left (f := planeRootDistance) measurable_planeRootDistance (x := w)
  have h := Measure.countable_meas_level_set_pos (μ := (volume : Measure ℝ)) hd
  simpa only [planeSphereArea_eq, pos_iff_ne_zero] using h

/-- Fubini gives a full-measure set of deterministic admissible positive
radii on this actual random nonnegative plane code. -/
theorem ae_positive_radius_planeSphereArea_zero
    (μ : Measure NonnegativeProperPlanePaths) [IsProbabilityMeasure μ] :
    ∀ᵐ r : ℝ ∂(volume : Measure ℝ).restrict (Ioi 0), ∀ᵐ w ∂μ, planeSphereArea w r = 0 := by
  have hSet : MeasurableSet {p : NonnegativeProperPlanePaths × ℝ | planeSphereArea p.1 p.2 = 0} :=
    measurable_planeSphereArea (measurableSet_singleton (0 : ℝ≥0∞))
  apply (Measure.ae_ae_comm hSet).mp
  refine ae_of_all _ (fun w => ae_iff.mpr ?_)
  exact (countable_planeSphereArea_ne_zero w).measure_zero _

/-- For any fixed positive radius, null radial mass follows from the exact
self-similarity of the raw coded law and radial Fubini. The same law is
pushed forward by the actual path dilation. -/
theorem planeSphereArea_zero_ae_of_coded_scaling
    (μ : Measure NonnegativeProperPlanePaths) [IsProbabilityMeasure μ]
    (hScale : ∀ (Λ : ℝ≥0) (hΛ : 0 < (Λ : ℝ)), μ.map (dilatedProperPlane Λ hΛ) = μ)
    {r : ℝ} (hr : 0 < r) : ∀ᵐ w ∂μ, planeSphereArea w r = 0 := by
  have hAE := ae_positive_radius_planeSphereArea_zero μ
  have hPos : ∀ᵐ s : ℝ ∂(volume : Measure ℝ).restrict (Ioi 0), 0 < s :=
    ae_restrict_mem measurableSet_Ioi
  have hGood : ∀ᵐ s : ℝ ∂(volume : Measure ℝ).restrict (Ioi 0),
      0 < s ∧ ∀ᵐ w ∂μ, planeSphereArea w s = 0 := hPos.and hAE
  have hVol : (volume : Measure ℝ).restrict (Ioi 0) ≠ 0 := by
    have hUnit : 0 < (volume : Measure ℝ).restrict (Ioi 0) (Ioo 0 1) := by
      rw [Measure.restrict_apply measurableSet_Ioo, inter_eq_left.mpr (fun _ hx => hx.1),
        Real.volume_Ioo, sub_zero, ENNReal.ofReal_one]
      exact zero_lt_one
    intro hz
    simp [hz] at hUnit
  let _ : NeBot (ae ((volume : Measure ℝ).restrict (Ioi 0))) := ae_neBot.mpr hVol
  obtain ⟨s,hs,hNull⟩ := hGood.exists
  let Λ : ℝ≥0 := (r/s).toNNReal
  have hΛeq : (Λ : ℝ) = r/s := Real.coe_toNNReal _ (div_nonneg hr.le hs.le)
  have hΛ : 0 < (Λ : ℝ) := hΛeq ▸ div_pos hr hs
  have hRatio : r / (Λ : ℝ) = s := by
    rw [hΛeq, div_div_eq_mul_div, mul_comm r, mul_div_cancel_right₀ _ hr.ne']
  have hA : ∀ᵐ w ∂μ, planeSphereArea (dilatedProperPlane Λ hΛ w) r = 0 := by
    filter_upwards [hNull] with w hw
    have he : planeSphereArea (dilatedProperPlane Λ hΛ w) r = ((Λ^4 : ℝ≥0) : ℝ≥0∞) *
        planeSphereArea w (r / (Λ : ℝ)) := labelledPlane_sphere_area_dilation Λ hΛ w r
    rw [he,hRatio,hw,mul_zero]
  have hMeas : MeasurableSet {w : NonnegativeProperPlanePaths | planeSphereArea w r = 0} :=
    (Measurable.of_uncurry_right (f := planeSphereArea) measurable_planeSphereArea (y := r))
      (measurableSet_singleton _)
  have hh := (ae_map_iff (measurable_dilatedProperPlane Λ hΛ).aemeasurable hMeas).mpr hA
  rwa [hScale Λ hΛ] at hh

end WP.V5.Brownian.TangentCoding
