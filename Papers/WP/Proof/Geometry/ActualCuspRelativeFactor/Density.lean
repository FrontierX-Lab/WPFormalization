import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Smooth
import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Bound

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.CuspRelative
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm
open WP.V5.Spectral.CuspPhysicalArea WP.V5.Spectral.FilledCuspMeasure
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal

lemma inner_height_gt_outer : uniformHeight outerCut < uniformHeight normInnerCut := by
  have hi : 0 < 2*Real.sinh normInnerCut := capCircumference_pos
  have hlt : 2*Real.sinh normInnerCut < 2*Real.sinh outerCut :=
    mul_lt_mul_of_pos_left (Real.sinh_lt_sinh.mpr
      (normInnerCut_le_outer.trans_lt (by norm_num))) (by norm_num)
  exact one_div_lt_one_div_of_lt hi hlt

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Literal ORIGINAL positive physical coordinates and the original cap
profile, including the CLOSED waist u=0 and every real angular value. -/
lemma relativeFactor_physical_point (j : Fin C.atlas.count) (theta u : ℝ) (hu : 0 ≤ u) :
    relativeFactor C j (projectedPhysical C j (uniformHeight normInnerCut) (theta,u)) =
      (CuspDisk.density capCircumference u*(uniformHeight normInnerCut+u))^2 := by
  have hpos : 0 < uniformHeight normInnerCut+u :=
    add_pos_of_pos_of_nonneg (uniform_height_pos normInnerCut normInnerCut_pos) hu
  have heq : projectedPhysical C j (uniformHeight normInnerCut) (theta,u) =
      heightPoint C j theta ⟨uniformHeight normInnerCut+u,hpos⟩ := by
    unfold projectedPhysical heightPoint
    rw [physicalPoint_upperPoint _ _ hpos]
  rw [heq,relativeFactor_heightPoint C j theta ⟨uniformHeight normInnerCut+u,hpos⟩
    (by linarith [inner_height_gt_outer]),heightRatio]
  simp only [add_sub_cancel_left]

private lemma cusp_parameter_density_eq (j : Fin C.atlas.count) :
    cuspParameterMeasure normInnerCut =
      ((parameterArea (uniformHeight normInnerCut)).restrict
        (parameterStrip normInnerCut (uniformHeight normInnerCut))).withDensity
      (fun p => ENNReal.ofReal (relativeFactor C j
        (projectedPhysical C j (uniformHeight normInnerCut) p))) := by
  let Y := uniformHeight normInnerCut
  let S := parameterStrip normInnerCut Y
  have hS : MeasurableSet S := parameterStrip_measurable normInnerCut Y
  have hw : Measurable (fun p => ENNReal.ofReal
      (relativeFactor C j (projectedPhysical C j Y p))) :=
    ((relativeFactor_continuous C j).measurable.comp (projectedPhysical_measurable C j Y)).ennreal_ofReal
  rw [cuspParameterMeasure,parameterArea,restrict_withDensity hS,restrict_withDensity hS,
    ←withDensity_mul _ (by fun_prop) hw]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem hS] with p hp
  have hu : 0 ≤ p.2 := by have hh := hp.2; change Y < Y+p.2 at hh; linarith
  have hy : 0 < Y+p.2 := add_pos_of_pos_of_nonneg (uniform_height_pos normInnerCut normInnerCut_pos) hu
  change ENNReal.ofReal (CuspDisk.density capCircumference p.2^2) =
    ENNReal.ofReal (1/(Y+p.2)^2) * ENNReal.ofReal (relativeFactor C j
      (projectedPhysical C j (uniformHeight normInnerCut) (p.1,p.2)))
  rw [relativeFactor_physical_point C j p.1 p.2 hu,←ENNReal.ofReal_mul (by positivity)]
  apply congrArg ENNReal.ofReal
  field_simp [hy.ne']
  rfl

private lemma physical_weighted_pushforward (j : Fin C.atlas.count) (Y : ℝ)
    (μ : Measure (ℝ × ℝ)) (w : OrbitSurface C.lift.group → ℝ≥0∞) (hw : Measurable w) :
    Measure.map (projectedPhysical C j Y) (μ.withDensity (w ∘ projectedPhysical C j Y)) =
      (Measure.map (projectedPhysical C j Y) μ).withDensity w := by
  ext s hs
  have hm := projectedPhysical_measurable C j Y
  rw [Measure.map_apply hm hs,withDensity_apply _ (hm hs),withDensity_apply _ hs,
    setLIntegral_map hs hw hm]
  rfl

/-- Exact identity with the PREVIOUSLY constructed actual cusp measure.
It is proved by the real physical Jacobian and original source area MP,
not supplied as a volume/metric law or an independent measure field. -/
theorem original_cusp_measure_eq_relative_density (j : Fin C.atlas.count) :
    cuspMeasure C j normInnerCut =
      ((OrbitSurface.area C.lift.group).restrict
        (cuspRegion C.lift.group normInnerCut (C.atlas.generator j))).withDensity
        (fun q => ENNReal.ofReal (relativeFactor C j q)) := by
  let Y := uniformHeight normInnerCut
  let w : OrbitSurface C.lift.group → ℝ≥0∞ := fun q => ENNReal.ofReal (relativeFactor C j q)
  have hw : Measurable w := (relativeFactor_continuous C j).measurable.ennreal_ofReal
  rw [cuspMeasure,cusp_parameter_density_eq C j]
  change Measure.map (projectedPhysical C j Y)
    (((parameterArea Y).restrict (parameterStrip normInnerCut Y)).withDensity
      (w ∘ projectedPhysical C j Y)) = _
  rw [physical_weighted_pushforward C j Y _ w hw,
    (physical_cusp_measurePreserving C j normInnerCut normInnerCut_pos
      (normInnerCut_le_outer.trans (by norm_num)) Y).map_eq]
end WP.V5.Spectral.CuspRelative
