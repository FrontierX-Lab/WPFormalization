import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCurveSpeed
import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassMetric
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.Segments

/-! Length calibration of the genuine projected old curves on the actual
filled surface of arbitrary total area. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory IsManifold
open scoped UpperHalfPlane MatrixGroups Topology Manifold ContDiff ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2,ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

/-- Literal old upper-plane projection into the sole filled carrier. -/
def groupOldProjection (z : ℂ) : FilledPoint Γ :=
  oldPoint Γ (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z))

lemma groupOldProjection_analyticAt (z : ℂ) (hz : 0<z.im) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω (groupOldProjection Γ) z :=
  (oldPoint_analytic Γ _).comp z
    ((OrbitSurface.analytic_projection Γ _).comp z (UpperHalfPlane.contMDiffAt_ofComplex hz))

/-- An actual whole-real-line C1 curve upstairs projects to a genuine
competitor in the original new length definition; no fixed chosen chart
radius or finite-area covering assertion is used. -/
theorem group_old_projection_curve_c1 (alpha : ℝ→ℂ) (ha : ContDiff ℝ 1 alpha)
    (hupper : ∀t, 0<(alpha t).im) : IsC1Curve (groupActualAtlas Γ) (groupOldProjection Γ∘alpha) := by
  have hcont : Continuous (groupOldProjection Γ∘alpha) := continuous_iff_continuousAt.mpr fun t =>
    (groupOldProjection_analyticAt Γ (alpha t) (hupper t)).continuousAt.comp ha.continuous.continuousAt
  refine ⟨hcont,?_⟩
  intro i t ht
  obtain ⟨p,hChart,_⟩ := groupActualAtlas_chart_weight Γ i
  rw [hChart] at ht ⊢
  have hmem : groupOldProjection Γ (alpha t)∈(chartAt ℂ p).source := ht
  have hc : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω
      ((chartAt ℂ p)∘groupOldProjection Γ) (alpha t) :=
    (contMDiffAt_of_mem_maximalAtlas (chart_mem_maximalAtlas p) hmem).comp (alpha t)
      (groupOldProjection_analyticAt Γ (alpha t) (hupper t))
  have hr : ContDiffAt ℝ 1 ((chartAt ℂ p)∘groupOldProjection Γ) (alpha t) :=
    (((contMDiffAt_iff_contDiffAt).mp hc).of_le (by simp)).restrict_scalars ℝ
  exact (hr.comp t ha.contDiffAt).contDiffWithinAt
/-- The actual modified upper-plane tensor is invariant under EVERY
original deck, with its true complex Jacobian, before selecting a chart. -/
private theorem group_old_weight_deck (gamma : Γ) (z : ℂ) (hz : 0<z.im) :
    groupOldWeight Γ (mobiusComplex (gamma:SL(2,ℝ)) z)*‖deriv (mobiusComplex (gamma:SL(2,ℝ))) z‖^2=
      groupOldWeight Γ z := by
  let x := UpperHalfPlane.ofComplex z
  have hx : (x:ℂ)=z := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos hz)
  have hp : OrbitSurface.projection Γ
      (UpperHalfPlane.ofComplex (mobiusComplex (gamma:SL(2,ℝ)) z))=
        OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z) := by
    change OrbitSurface.projection Γ (UpperHalfPlane.ofComplex
      (((gamma:SL(2,ℝ)) • UpperHalfPlane.ofComplex z:ℍ):ℂ))=_
    rw [UpperHalfPlane.ofComplex_apply]
    exact OrbitSurface.projection_smul Γ gamma x
  have hmetric : 1/z.im^2=(1/(mobiusComplex (gamma:SL(2,ℝ)) z).im^2)*
      ‖deriv (mobiusComplex (gamma:SL(2,ℝ))) z‖^2 := by
    have hi : x.im=z.im := congrArg Complex.im hx
    have hmi : (mobiusComplex (gamma:SL(2,ℝ)) z).im=((gamma:SL(2,ℝ)) • x).im := rfl
    have hh := mobius_hyperbolic_weight (gamma:SL(2,ℝ)) x
    rw [hx,hi,←hmi] at hh
    exact hh
  change oldWeightFromFactor Γ (groupModifiedOldFactor Γ) (mobiusComplex (gamma:SL(2,ℝ)) z) *
    ‖deriv (mobiusComplex (gamma:SL(2,ℝ))) z‖^2 = oldWeightFromFactor Γ (groupModifiedOldFactor Γ) z
  unfold oldWeightFromFactor
  rw [hp]
  calc
    _ = groupModifiedOldFactor Γ (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex z))*
        ((1/(mobiusComplex (gamma:SL(2,ℝ)) z).im^2)*‖deriv (mobiusComplex (gamma:SL(2,ℝ))) z‖^2) := by ring
    _ = _ := by rw [←hmetric];ring

/-- Exact speed of an arbitrary ORIGINAL upstairs C1 path after actual
projection into the sole filling. No chosen local covering radius is
required: the local old chart is calibrated by its true deck germ. -/
theorem group_old_projection_curve_speed (alpha : ℝ→ℂ) (ha : ContDiff ℝ 1 alpha)
    (hupper : ∀t, 0<(alpha t).im) (t : ℝ) :
    curveSpeed (groupActualWeight Γ) (groupOldProjection Γ∘alpha) t=
      Real.sqrt (groupOldWeight Γ (alpha t))*‖fderiv ℝ alpha t 1‖ := by
  let x := UpperHalfPlane.ofComplex (alpha t)
  have hx : (x:ℂ)=alpha t := congrArg UpperHalfPlane.coe (UpperHalfPlane.ofComplex_apply_of_im_pos (hupper t))
  let p := OrbitSurface.projection Γ x
  let gamma := groupOldProjection Γ∘alpha
  let q := oldPoint Γ p
  have hp : gamma t∈(chartAt ℂ q).source := oldFilledChart_mem_source Γ p
  obtain ⟨delta,hgerm⟩ := oldChart_projection_deck_germ Γ p x (mem_chart_source ℂ p)
  rw [hx] at hgerm
  have hcoord : ((chartAt ℂ q)∘gamma)=ᶠ[𝓝 t](mobiusComplex (delta:SL(2,ℝ))∘alpha) := by
    filter_upwards [ha.continuous.continuousAt.eventually hgerm] with s hs
    change oldFilledChart Γ p (oldPoint Γ
      (OrbitSurface.projection Γ (UpperHalfPlane.ofComplex (alpha s))))=_
    rw [oldFilledChart_oldPoint]
    exact hs
  have hM := UpperHalfPlane.analyticAt_smul
    (g:=Matrix.SpecialLinearGroup.mapGL ℝ (delta:SL(2,ℝ))) (by simp) x
  change AnalyticAt ℂ (mobiusComplex (delta:SL(2,ℝ))) (x:ℂ) at hM
  rw [hx] at hM
  have hD := (hM.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).comp t
    ((ha.differentiable (by norm_num) t).hasFDerivAt)
  have hder : fderiv ℝ ((chartAt ℂ q)∘gamma) t 1=
      deriv (mobiusComplex (delta:SL(2,ℝ))) (alpha t)*fderiv ℝ alpha t 1 := by
    rw [hcoord.fderiv_eq,hD.fderiv]
    change fderiv ℝ alpha t 1*deriv (mobiusComplex (delta:SL(2,ℝ))) (alpha t)=_
    exact mul_comm _ _
  have hpoint : (chartAt ℂ q) (gamma t)=mobiusComplex (delta:SL(2,ℝ)) (alpha t) := hcoord.self_of_nhds
  have hval := group_old_weight_deck Γ delta (alpha t) (hupper t)
  have hzpos : 0<(mobiusComplex (delta:SL(2,ℝ)) (alpha t)).im := by
    change 0<((delta:SL(2,ℝ)) • x).im
    exact UpperHalfPlane.im_pos _
  have hsqrt : Real.sqrt (groupOldWeight Γ (mobiusComplex (delta:SL(2,ℝ)) (alpha t)))*
      ‖deriv (mobiusComplex (delta:SL(2,ℝ))) (alpha t)‖=Real.sqrt (groupOldWeight Γ (alpha t)) := by
    apply (sq_eq_sq₀ (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)) (Real.sqrt_nonneg _)).mp
    rw [mul_pow,Real.sq_sqrt (groupOldWeight_positive Γ _ hzpos).le,
      Real.sq_sqrt (groupOldWeight_positive Γ _ (hupper t)).le]
    exact hval
  rw [(group_curve_speed_readout Γ gamma (group_old_projection_curve_c1 Γ alpha ha hupper) q t hp).2,hpoint]
  change Real.sqrt (groupOldWeight Γ _)*‖fderiv ℝ ((chartAt ℂ q)∘gamma) t 1‖=_
  rw [hder,norm_mul,←mul_assoc,hsqrt]
/-- Original projected-path length, not a replacement covering metric. -/
theorem group_old_projection_curve_length (alpha : ℝ→ℂ) (ha : ContDiff ℝ 1 alpha)
    (hu : ∀t, 0<(alpha t).im) :
    curveLength (groupActualWeight Γ) (groupOldProjection Γ∘alpha)=
      ∫⁻t in Icc (0:ℝ) 1, ENNReal.ofReal
        (Real.sqrt (groupOldWeight Γ (alpha t))*‖fderiv ℝ alpha t 1‖) := by
  unfold curveLength
  exact setLIntegral_congr_fun measurableSet_Icc fun t _ =>
    congrArg ENNReal.ofReal (group_old_projection_curve_speed Γ alpha ha hu t)

/-- Any original upstairs global C1 competitor bounds the SAME actual
new path-infimum, even when no ONE chosen old chart contains its image. -/
theorem group_intrinsicEDist_le_old_projection_integral (alpha : ℝ→ℂ) (ha : ContDiff ℝ 1 alpha)
    (hu : ∀t, 0<(alpha t).im) :
    intrinsicEDist (groupActualWeight Γ) (groupOldProjection Γ (alpha 0)) (groupOldProjection Γ (alpha 1))≤
      ∫⁻t in Icc (0:ℝ) 1, ENNReal.ofReal
        (Real.sqrt (groupOldWeight Γ (alpha t))*‖fderiv ℝ alpha t 1‖) :=
  (intrinsicEDist_le_curveLength (groupActualWeight Γ) (group_old_projection_curve_c1 Γ alpha ha hu) rfl rfl).trans_eq
    (group_old_projection_curve_length Γ alpha ha hu)


end WP.V5.Spectral.ActualFilledNormal
