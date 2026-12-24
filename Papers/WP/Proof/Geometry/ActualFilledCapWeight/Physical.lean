import Papers.WP.Proof.Geometry.ActualFilledCapWeight.Radial
import Papers.WP.Proof.Geometry.ActualCuspCenterTransition.FilledGraph
import Papers.WP.Proof.Geometry.ActualCuspEuclideanArea.MetricArea
import Papers.WP.Proof.Geometry.ActualCuspRelativeFactor.Whole

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.FilledCapWeight
open WP.V5.Spectral.CuspRelative WP.V5.Spectral.CuspDisk
open WP.V5.Spectral.CuspCenterTransition WP.V5.Spectral.CuspEuclideanArea
open WP.V5.Spectral.UniformCusps WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.CuspPhysicalArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Task2.CriticalMoving Set
open scoped UpperHalfPlane MatrixGroups

lemma centerWeight_scaled_rotation (c : ℂ) (hc : ‖c‖ = 1) (w : ℂ) :
    centerWeight ((capRadius:ℂ)*w*c) = diskFactor capCircumference w/capRadius^2 := by
  have hr : (capRadius:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr capRadius_positive.ne'
  have he : ((capRadius:ℂ)*w*c)/(capRadius:ℂ) = w*c := by field_simp
  rw [centerWeight,he,diskFactor_unit_rotation _ c hc w]

/-- Exact physical Jacobian in the SAME original stock center coordinate,
for all physical offsets (including the old exterior buffer) and angles. -/
theorem centerWeight_physical_pullback (c : ℂ) (hc : ‖c‖ = 1) (p : ℝ × ℝ) :
    centerWeight ((capRadius:ℂ)*expPhysical p*c) *
      ((2*Real.pi)^2*‖(capRadius:ℂ)*expPhysical p*c‖^2) = (CuspDisk.density capCircumference p.2)^2 := by
  rw [centerWeight_scaled_rotation c hc,norm_mul,norm_mul,hc,mul_one,
    Complex.norm_real,Real.norm_of_nonneg capRadius_positive.le,mul_pow]
  calc
    _ = diskFactor capCircumference (expPhysical p) * ((2*Real.pi)^2*‖expPhysical p‖^2) := by
      field_simp [capRadius_positive.ne']
    _ = _ := positive_disk_metric_pullback _ p

variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- The FULL constructed old-part tensor at the same actual physical cusp
point. Its range includes every actual old exterior stock-chart point,
not only positive offsets from the modified waist. -/
theorem oldModifiedFactor_physical_point (j : Fin C.atlas.count) (theta u : ℝ)
    (hu : uniformHeight (1/4:ℝ) < uniformHeight normInnerCut+u) :
    oldModifiedFactor C (projectedPhysical C j (uniformHeight normInnerCut) (theta,u)) =
      (CuspDisk.density capCircumference u*(uniformHeight normInnerCut+u))^2 := by
  have hpos : 0 < uniformHeight normInnerCut+u := (uniform_height_pos (1/4:ℝ) (by norm_num)).trans hu
  let q := projectedPhysical C j (uniformHeight normInnerCut) (theta,u)
  have heq : q = heightPoint C j theta ⟨uniformHeight normInnerCut+u,hpos⟩ := by
    unfold q projectedPhysical heightPoint
    rw [physicalPoint_upperPoint _ _ hpos]
  have hq : q ∈ outerRegion C j := by rw [heq];exact heightPoint_mem_outer C j theta _ hu
  have hcusp : GlobalCollarFactor.globalFactor C q = 1 :=
    GlobalCollarFactor.globalFactor_eq_one_on_original_cusp C outerCut outerCut_pos le_rfl j q hq
  change oldModifiedFactor C q = _
  rw [oldModifiedFactor,hcusp,mul_one,capFactor_eq_single C j q hq,heq,
    relativeFactor_heightPoint C j theta ⟨uniformHeight normInnerCut+u,hpos⟩ hu,heightRatio]
  simp only [add_sub_cancel_left]
end WP.V5.Spectral.FilledCapWeight
