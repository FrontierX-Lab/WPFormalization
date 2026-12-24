import Papers.WP.Proof.Geometry.ActualShortCollarSelection.PeriodBuffer
import Papers.WP.Proof.Geometry.ActualCollarInflation.FiniteFamily
import Papers.WP.Proof.Geometry.ActualFilledCuspMeasure.Norm

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ModifiedArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.CuspAngularNorm
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Task2.CriticalMoving Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma:SurfaceGroup} {n:ℕ} (C:LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group:=C.discrete
local instance : IsCancelSMul C.lift.group ℍ:=C.free
local instance : MeasurableSpace (FilledPoint C.lift.group):=borel _
local instance : BorelSpace (FilledPoint C.lift.group):=⟨rfl⟩

/-- The complete original short-class list, with actual finite area
provided internally from the SAME source core and cusp tails. -/
abbrev sourceShortClasses:=allShortClasses C.lift.group (source_actual_area_finite C)

/-- Only the genuine ADDED collar areas are summed. Every actual short
unoriented class occurs once, in its SAME computed primitive axis frame. -/
def selectedAddedMeasure:Measure (OrbitSurface C.lift.group):=
  actualFiniteAddedMeasure (sourceShortClasses C) C.lift.group collarB
    (classDeck C.lift.group) (classDeck_hyperbolic C.lift.group)
    (fun c=> Real.arsinh (1/Real.sinh (translationLength (classDeck C.lift.group c)/2)))

/-- Concrete old-part area of the original cap-plus-collar modification.
Its realization as the final global metric area is a subsequent obligation. -/
def modifiedOldMeasure:Measure (OrbitSurface C.lift.group):=
  regularizedMeasure C normInnerCut normInnerCut_pos+selectedAddedMeasure C

/-- The same measure carried by the SOLE original filled point space.
No second filled carrier or arbitrary volume data is introduced. -/
def filledModifiedMeasure:Measure (FilledPoint C.lift.group):=
  Measure.map (oldPoint C.lift.group) (modifiedOldMeasure C)

lemma original_cusp_measure_le_modified:
    regularizedMeasure C normInnerCut normInnerCut_pos≤ modifiedOldMeasure C:=
  le_add_of_nonneg_right bot_le

lemma filled_cusp_measure_le_modified:
    filledMeasure C normInnerCut normInnerCut_pos≤ filledModifiedMeasure C:=
  Measure.map_mono (original_cusp_measure_le_modified C)
    (continuous_oldPoint C.lift.group).measurable

lemma filled_modified_mass:
    filledModifiedMeasure C univ=modifiedOldMeasure C univ:=by
  rw [filledModifiedMeasure,Measure.map_apply (continuous_oldPoint C.lift.group).measurable MeasurableSet.univ,
    Set.preimage_univ]

/-- Exact same-point integral dictionary, without changing the original
function or angular/radial normalization. -/
theorem filled_modified_lintegral (F:FilledPoint C.lift.group→ℝ≥0∞) (hF:Measurable F):
    (∫⁻x,F x ∂filledModifiedMeasure C)=∫⁻x,F (oldPoint C.lift.group x) ∂modifiedOldMeasure C:=
  lintegral_map hF (continuous_oldPoint C.lift.group).measurable
end WP.V5.Spectral.ModifiedArea
