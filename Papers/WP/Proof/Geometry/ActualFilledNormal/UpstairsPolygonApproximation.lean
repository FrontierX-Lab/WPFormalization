import Papers.WP.Proof.Geometry.ActualFilledNormal.UpstairsPolygonBorel
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.MetricPathSlope

/-! The finite polygonal infimum in the original upper half-plane is no
larger than the physical line integral of any actual C1 competitor. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set Filter MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups Topology ENNReal Interval

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

private def liftedPolygonInfimum (z w : ℍ) : ℝ≥0∞ := ⨅ L : List ℍ, groupUpstairsPolygon Γ z L w

private theorem liftedPolygonInfimum_le_chord (z w : ℍ) :
    liftedPolygonInfimum Γ z w ≤ groupUpstairsChord Γ z w :=
  iInf_le (fun L => groupUpstairsPolygon Γ z L w) []

private theorem liftedPolygonInfimum_ne_top (z w : ℍ) : liftedPolygonInfimum Γ z w ≠ ⊤ :=
  ne_top_of_le_ne_top (groupUpstairsChord_ne_top Γ z w) (liftedPolygonInfimum_le_chord Γ z w)

private theorem liftedPolygonInfimum_self (z : ℍ) : liftedPolygonInfimum Γ z z = 0 :=
  le_antisymm ((liftedPolygonInfimum_le_chord Γ z z).trans_eq (groupUpstairsChord_self Γ z)) bot_le

private theorem upstairsPolygon_append (z u w : ℍ) (L T : List ℍ) :
    groupUpstairsPolygon Γ z (L ++ u :: T) w =
      groupUpstairsPolygon Γ z L u + groupUpstairsPolygon Γ u T w := by
  induction L generalizing z with
  | nil => rfl
  | cons v L ih =>
    simp only [List.cons_append,groupUpstairsPolygon,ih,add_assoc]

private theorem liftedPolygonInfimum_triangle (z u w : ℍ) :
    liftedPolygonInfimum Γ z w ≤ liftedPolygonInfimum Γ z u + liftedPolygonInfimum Γ u w := by
  unfold liftedPolygonInfimum
  simp_rw [ENNReal.iInf_add,ENNReal.add_iInf]
  exact le_iInf fun L => le_iInf fun T =>
    (iInf_le (fun V => groupUpstairsPolygon Γ z V w) (L ++ u :: T)).trans_eq
      (upstairsPolygon_append Γ z u w L T)

private theorem liftedPolygonInfimum_increment (z u w : ℍ) :
    (liftedPolygonInfimum Γ z w).toReal - (liftedPolygonInfimum Γ z u).toReal ≤
      (groupUpstairsChord Γ u w).toReal := by
  apply sub_le_iff_le_add.mpr
  rw [add_comm (groupUpstairsChord Γ u w).toReal,
    ← ENNReal.toReal_add (liftedPolygonInfimum_ne_top Γ z u) (groupUpstairsChord_ne_top Γ u w)]
  exact ENNReal.toReal_mono
    (ENNReal.add_ne_top.mpr ⟨liftedPolygonInfimum_ne_top Γ z u,groupUpstairsChord_ne_top Γ u w⟩)
    ((liftedPolygonInfimum_triangle Γ z u w).trans
      (add_le_add le_rfl (liftedPolygonInfimum_le_chord Γ u w)))

private theorem continuous_liftedPolygonInfimum_toReal (z : ℍ) :
    Continuous (fun w : ℍ => (liftedPolygonInfimum Γ z w).toReal) := by
  apply continuous_iff_continuousAt.mpr
  intro w
  change Tendsto (fun u => (liftedPolygonInfimum Γ z u).toReal) (𝓝 w)
    (𝓝 (liftedPolygonInfimum Γ z w).toReal)
  apply tendsto_iff_dist_tendsto_zero.mpr
  have hA : Tendsto (fun u : ℍ => groupUpstairsChord Γ w u) (𝓝 w) (𝓝 0) := by
    rw [← groupUpstairsChord_self Γ w]
    exact ((continuous_groupUpstairsChord Γ).comp (continuous_const.prodMk continuous_id)).continuousAt
  have hB : Tendsto (fun u : ℍ => groupUpstairsChord Γ u w) (𝓝 w) (𝓝 0) := by
    rw [← groupUpstairsChord_self Γ w]
    exact ((continuous_groupUpstairsChord Γ).comp (continuous_id.prodMk continuous_const)).continuousAt
  have hLim : Tendsto (fun u : ℍ =>
      (groupUpstairsChord Γ w u).toReal + (groupUpstairsChord Γ u w).toReal) (𝓝 w) (𝓝 0) := by
    have ha := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hA
    have hb := (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hB
    simpa only [Function.comp_apply,ENNReal.toReal_zero,add_zero] using ha.add hb
  apply squeeze_zero (fun _ => dist_nonneg) _ hLim
  intro u
  rw [Real.dist_eq,abs_le]
  have h₁ := liftedPolygonInfimum_increment Γ z w u
  have h₂ := liftedPolygonInfimum_increment Γ z u w
  exact ⟨by linarith [ENNReal.toReal_nonneg (a := groupUpstairsChord Γ w u)],
    by linarith [ENNReal.toReal_nonneg (a := groupUpstairsChord Γ u w)]⟩

private theorem group_chord_right_speed (α : ℝ → ℂ) (hα : ContDiff ℝ 1 α)
    (hUpper : ∀ t, 0 < (α t).im) (t : ℝ) (ε : ℝ) (hε : 0 < ε) :
    ∀ᶠ s in 𝓝[>] t,
      (groupUpstairsChord Γ ⟨α t,hUpper t⟩ ⟨α s,hUpper s⟩).toReal ≤
        (Real.sqrt (groupOldWeight Γ (α t)) * ‖deriv α t‖ + ε) * (s-t) := by
  let A := Real.sqrt (groupOldWeight Γ (α t))
  let B := ‖deriv α t‖
  have ha : 0 ≤ A := Real.sqrt_nonneg _
  have hb : 0 ≤ B := norm_nonneg _
  let D := min 1 (ε / (A+B+1))
  have hD : 0 < D := lt_min zero_lt_one (div_pos hε (by positivity))
  have hD₁ : D ≤ 1 := min_le_left _ _
  have hError : (A+D)*(B+D) ≤ A*B+ε := by
    have hLe := mul_le_mul_of_nonneg_left (show A+B+D ≤ A+B+1 by linarith) hD.le
    have hB : D*(A+B+1) ≤ ε := (le_div_iff₀ (show 0 < A+B+1 by positivity)).mp (min_le_right _ _)
    nlinarith
  have hW : ContinuousAt (fun z => Real.sqrt (groupOldWeight Γ z)) (α t) :=
    Real.continuous_sqrt.continuousAt.comp (groupOldWeight_smoothAt Γ (α t) (hUpper t)).continuousAt
  obtain ⟨r,hr,hR⟩ := Metric.mem_nhds_iff.mp (hW.eventually (gt_mem_nhds (lt_add_of_pos_right _ hD)))
  have hBall : ∀ᶠ z : ℂ in 𝓝 (α t), z ∈ ball (α t) r := ball_mem_nhds _ hr
  have hNear : ∀ᶠ s in 𝓝[>] t, ‖α s - α t‖ < r := by
    have hN : ∀ᶠ s : ℝ in 𝓝 t, α s ∈ ball (α t) r :=
      hα.continuous.continuousAt.eventually hBall
    have hRight : ∀ᶠ s : ℝ in 𝓝[>] t, α s ∈ ball (α t) r := nhdsWithin_le_nhds hN
    exact hRight.mono (fun _ hs => by simpa only [mem_ball,dist_eq_norm] using hs)
  have hTail : Tendsto (fun s => ‖slope α t s‖) (𝓝[>] t) (𝓝 B) :=
    continuous_norm.continuousAt.tendsto.comp
      ((hα.differentiable (by simp) t).hasDerivAt.tendsto_slope.mono_left
        (nhdsWithin_mono _ fun _ hs => hs.ne'))
  have hSlope : ∀ᶠ s in 𝓝[>] t, ‖slope α t s‖ < B+D :=
    hTail.eventually (gt_mem_nhds (lt_add_of_pos_right _ hD))
  filter_upwards [hNear,hSlope,eventually_mem_nhdsWithin (s := Ioi t)] with s hs hSlope hst
  have hspos : 0 < s-t := sub_pos.mpr hst
  have hNorm : ‖α s-α t‖ ≤ (B+D)*(s-t) := by
    rw [slope_def_module,norm_smul,norm_inv,Real.norm_eq_abs,abs_of_pos hspos,← div_eq_inv_mul] at hSlope
    exact ((div_lt_iff₀ hspos).mp hSlope).le
  have hChord := groupUpstairsChord_le_of_sqrt_bound Γ
    ⟨α t,hUpper t⟩ ⟨α s,hUpper s⟩ (A+D) (by positivity) (by
      intro u
      have hu : flatSegment (α t) (α s) u ∈ ball (α t) r := by
        rw [mem_ball,dist_eq_norm]
        exact (flatSegment_stays (α t) (α s) u).trans_lt hs
      exact (hR hu).le)
  apply (ENNReal.toReal_le_of_le_ofReal (by positivity)
    (hChord.trans (ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left hNorm (by positivity))))).trans
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right hError hspos.le

/-- The true weighted length of an original upstairs C¹ curve bounds the
infimum over all finite physical lifted polygons between its endpoints. -/
private theorem liftedPolygonInfimum_le_upstairs_curve (α : ℝ → ℂ) (hα : ContDiff ℝ 1 α)
    (hUpper : ∀ t, 0 < (α t).im) :
    liftedPolygonInfimum Γ ⟨α 0,hUpper 0⟩ ⟨α 1,hUpper 1⟩ ≤
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal
        (Real.sqrt (groupOldWeight Γ (α t)) * ‖fderiv ℝ α t (1:ℝ)‖) := by
  let Z (t : ℝ) : ℍ := ⟨α t,hUpper t⟩
  let f (t : ℝ) := (liftedPolygonInfimum Γ (Z 0) (Z t)).toReal
  let g (t : ℝ) := Real.sqrt (groupOldWeight Γ (α t)) * ‖deriv α t‖
  have hZ : Continuous Z := UpperHalfPlane.isEmbedding_coe.continuous_iff.mpr hα.continuous
  have hf : Continuous f := (continuous_liftedPolygonInfimum_toReal Γ (Z 0)).comp hZ
  have hG : Continuous g := by
    have hc : Continuous (fun t => groupOldWeight Γ (α t)) :=
      continuous_iff_continuousAt.mpr (fun t =>
        (groupOldWeight_smoothAt Γ (α t) (hUpper t)).continuousAt.comp hα.continuous.continuousAt)
    exact (Real.continuous_sqrt.comp hc).mul hα.continuous_deriv_one.norm
  have hBound := sub_le_integral_of_right_increment_bound f g (by norm_num : (0:ℝ) ≤ 1)
    hf.continuousOn hG (by
      intro t _ ε hε
      filter_upwards [group_chord_right_speed Γ α hα hUpper t ε hε] with s hs
      exact (liftedPolygonInfimum_increment Γ (Z 0) (Z t) (Z s)).trans hs)
  have hf0 : f 0 = 0 := by simp [f,liftedPolygonInfimum_self]
  rw [hf0,sub_zero] at hBound
  have hInt : ENNReal.ofReal (∫ t in (0:ℝ)..1, g t) =
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal (g t) := by
    rw [intervalIntegral.integral_of_le (by norm_num : (0:ℝ) ≤ 1),← integral_Icc_eq_integral_Ioc]
    exact ofReal_integral_eq_lintegral_ofReal hG.integrableOn_Icc (Eventually.of_forall (fun t => by dsimp [g]; positivity))
  have h := ENNReal.ofReal_le_ofReal hBound
  rw [hInt,show ENNReal.ofReal (f 1) = liftedPolygonInfimum Γ (Z 0) (Z 1) from
    ENNReal.ofReal_toReal (liftedPolygonInfimum_ne_top _ _ _)] at h
  simpa only [g,fderiv_apply_one_eq_deriv] using h

open WP.V5.Local WP.V5.Local.Representation WP.V5.Stage1

local instance curveLiftDiscrete (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    DiscreteTopology l.group := CoherentLift.lift_discrete (Deck G) l

local instance curveLiftFree (G : SurfaceGroup) (l : SL2Lift (Deck G)) :
    IsCancelSMul l.group ℍ := by
  let := CoherentLift.native_free_of_torsionFree (Deck G) G.property.2
  exact CoherentLift.lift_free (Deck G) l

/-- Dense-anchor physical polygon costs are bounded by any actual lifted
old C¹ competitor between the same original representatives. -/
theorem groupCountablePolygonCost_le_upstairs_curve (G : SurfaceGroup) (l : SL2Lift (Deck G))
    (anchors : ℕ → ℍ) (hDense : DenseRange anchors) (z w : ℍ) (b : l.group)
    (α : ℝ → ℂ) (hα : ContDiff ℝ 1 α) (hu : ∀ t, 0 < (α t).im)
    (h₀ : α 0 = (z : ℂ)) (h₁ : α 1 = (((b : SL(2,ℝ)) • w : ℍ) : ℂ)) :
    groupCountablePolygonCost G l anchors z w ≤
      ∫⁻ t in Icc (0:ℝ) 1, ENNReal.ofReal
        (Real.sqrt (groupOldWeight l.group (α t)) * ‖fderiv ℝ α t (1:ℝ)‖) := by
  have hZ : (⟨α 0,hu 0⟩ : ℍ) = z := UpperHalfPlane.ext h₀
  have hW : (⟨α 1,hu 1⟩ : ℍ) = (l.equivalence b : PSL2) • w := by
    rw [CoherentLift.lift_action]
    exact UpperHalfPlane.ext h₁
  refine (show groupCountablePolygonCost G l anchors z w ≤
    liftedPolygonInfimum l.group z ((l.equivalence b : PSL2) • w) from
      le_iInf (groupCountablePolygonCost_le_upstairsPolygon G l anchors hDense z w (l.equivalence b))).trans ?_
  rw [← hZ,← hW]
  exact liftedPolygonInfimum_le_upstairs_curve l.group α hα hu

end WP.V5.Spectral.ActualFilledNormal
