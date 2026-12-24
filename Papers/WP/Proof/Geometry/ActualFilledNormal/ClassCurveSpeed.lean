import Papers.WP.Proof.Geometry.ActualFilledWeightCocycle.ClassAtlas
import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.CurveReadout
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Elementary

/-! Read the actual unit-time length on the whole finite or infinite
filled carrier, and identify it on the same finite WP source. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Geometry.ConformalNormal WP.V5.Geometry.ConformalNormal.MetricConstruction

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]

theorem group_curve_speed_readout
    (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve (groupActualAtlas Γ) γ)
    (p : FilledPoint Γ) (t : ℝ) (ht : γ t ∈ (chartAt ℂ p).source) :
    ContDiffAt ℝ 1 ((chartAt ℂ p) ∘ γ) t ∧
      curveSpeed (groupActualWeight Γ) γ t =
        Real.sqrt (groupPointCoefficient Γ p (chartAt ℂ p (γ t))) *
          ‖fderiv ℝ ((chartAt ℂ p) ∘ γ) t 1‖ :=
  filled_curve_speed_readout Γ (groupActualAtlas Γ) (groupActualWeight Γ)
    (groupPointCoefficient Γ) (groupActualAtlas_chart_weight Γ) (groupPointCoefficient_positive Γ)
    (groupPointCoefficient_transition Γ) γ hγ p t ht

theorem group_curveSpeed_continuous (γ : ℝ → FilledPoint Γ)
    (hγ : IsC1Curve (groupActualAtlas Γ) γ) :
    Continuous (curveSpeed (groupActualWeight Γ) γ) := by
  apply continuous_iff_continuousAt.mpr
  intro t
  let p := γ t
  let H := (chartAt ℂ p) ∘ γ
  have ht : γ t ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hRead := group_curve_speed_readout Γ γ hγ p t ht
  have hNear : ∀ᶠ r in 𝓝 t, γ r ∈ (chartAt ℂ p).source :=
    hγ.1.continuousAt.eventually ((chartAt ℂ p).open_source.mem_nhds ht)
  have hEq : curveSpeed (groupActualWeight Γ) γ =ᶠ[𝓝 t]
      fun r => Real.sqrt (groupPointCoefficient Γ p (H r)) * ‖fderiv ℝ H r 1‖ :=
    hNear.mono (fun r hr => (group_curve_speed_readout Γ γ hγ p r hr).2)
  have hc : ContinuousAt (groupPointCoefficient Γ p) (H t) :=
    ((groupPointCoefficient_smoothOn Γ p).contDiffAt
      ((chartAt ℂ p).open_target.mem_nhds ((chartAt ℂ p).map_source ht))).continuousAt
  have h₁ : ContinuousAt (fun r => Real.sqrt (groupPointCoefficient Γ p (H r))) t :=
    Real.continuous_sqrt.continuousAt.comp (hc.comp hRead.1.continuousAt)
  have h₂ : ContinuousAt (fun r => ‖fderiv ℝ H r 1‖) t :=
    ((hRead.1.continuousAt_fderiv (by norm_num)).clm_apply continuousAt_const).norm
  exact (h₁.mul h₂).congr hEq.symm

open WP.V5.Local.Representation (SurfaceGroup)
open WP.V5.Local.WPSource

section FiniteComparison

variable {G : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry G n)
local instance filledClassSpeedDiscrete1 : DiscreteTopology C.lift.group := C.discrete
local instance filledClassSpeedFree1 : IsCancelSMul C.lift.group ℍ := C.free

theorem group_isC1Curve_iff_finite (γ : ℝ → FilledPoint C.lift.group) :
    IsC1Curve (groupActualAtlas C.lift.group) γ ↔ IsC1Curve (actualAtlas C) γ := by
  constructor
  · intro hγ
    refine ⟨hγ.1,?_⟩
    intro i t ht
    exact (group_curve_speed_readout C.lift.group γ hγ (chartBase C i) t ht).1.contDiffWithinAt
  · intro hγ
    refine ⟨hγ.1,?_⟩
    intro i t ht
    obtain ⟨p,hChart,_⟩ := groupActualAtlas_chart_weight C.lift.group i
    rw [hChart] at ht ⊢
    exact (original_curve_speed_readout C γ hγ p t ht).1.contDiffWithinAt

theorem group_curveLength_eq_finite (γ : ℝ → FilledPoint C.lift.group)
    (hγ : IsC1Curve (actualAtlas C) γ) :
    curveLength (groupActualWeight C.lift.group) γ = curveLength (actualWeight C) γ := by
  have hγ' := (group_isC1Curve_iff_finite C γ).mpr hγ
  apply lintegral_congr
  intro t
  congr 1
  let p := γ t
  have ht : γ t ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  rw [(group_curve_speed_readout C.lift.group γ hγ' p t ht).2,
    (original_curve_speed_readout C γ hγ p t ht).2,groupPointCoefficient_eq_pointCoefficient C]

/-- The arbitrary-area intrinsic path formula equals the already verified
finite actual metric formula on the same filled source, before introducing
any auxiliary complete metric on the infinite surface. -/
theorem group_intrinsicEDist_eq_finite (p q : FilledPoint C.lift.group) :
    intrinsicEDist (groupActualWeight C.lift.group) p q =
      intrinsicEDist (actualWeight C) p q := by
  apply le_antisymm
  · apply le_iInf
    intro γ
    apply le_iInf
    intro hγ
    apply le_iInf
    intro hp
    apply le_iInf
    intro hq
    rw [← group_curveLength_eq_finite C γ hγ]
    exact intrinsicEDist_le_curveLength _ ((group_isC1Curve_iff_finite C γ).mpr hγ) hp hq
  · apply le_iInf
    intro γ
    apply le_iInf
    intro hγ
    apply le_iInf
    intro hp
    apply le_iInf
    intro hq
    have hγ' := (group_isC1Curve_iff_finite C γ).mp hγ
    rw [group_curveLength_eq_finite C γ hγ']
    exact intrinsicEDist_le_curveLength _ hγ' hp hq

end FiniteComparison
end WP.V5.Spectral.ActualFilledNormal
