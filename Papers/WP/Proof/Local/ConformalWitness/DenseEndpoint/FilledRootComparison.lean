import Papers.WP.Proof.Local.ConformalWitness.DenseEndpoint.RootDensityComparison
import Papers.WP.Proof.Geometry.ActualModifiedArea.Measure

/-! The (N.5) pointwise estimate on the actual common filled carrier,
using every selected physical collar and the literal capped cusp measure. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 500000
open MeasureTheory Set
open scoped UpperHalfPlane MatrixGroups ENNReal

namespace WP.V5.Local.ConformalWitness.DenseEndpoint

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.CuspAngularNorm

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- For a bounded nonnegative test on the sole original filled surface,
the actual old-area root integral is dominated by its actual modified
area integral with the exponential original deep cusp error. -/
theorem actual_filled_modified_area_controls_old_root_test
    (τ : ℝ) (hτ : 0 ≤ τ) (hn : 3 ≤ n)
    (hArea : OrbitSurface.area C.lift.group univ =
      ENNReal.ofReal (2*Real.pi*((n : ℝ)-2)))
    (F : FilledPoint C.lift.group → ℝ≥0∞) (hF : Measurable F) (hBound : ∀ p, F p ≤ 1) :
    let μ := OrbitSurface.area C.lift.group
    (μ univ)⁻¹ * (∫⁻ p, F (oldPoint C.lift.group p) ∂μ) ≤
      ((μ univ)⁻¹ * ENNReal.ofReal (rootDensityCoefficient normInnerCut τ)) *
        (∫⁻ p, F p ∂filledModifiedMeasure C) +
        ENNReal.ofReal ((3 * (2*Real.sinh normInnerCut)/(2*Real.pi))*Real.exp (-τ)) := by
  rw [filled_modified_lintegral C F hF]
  exact original_area_root_test_le_modified_with_deep_tail C normInnerCut τ normInnerCut_pos
    (normInnerCut_le_outer.trans (by norm_num)) hτ hn hArea (modifiedOldMeasure C)
    (original_cusp_measure_le_modified C) (fun p => F (oldPoint C.lift.group p)) (fun p => hBound _)

end WP.V5.Local.ConformalWitness.DenseEndpoint
