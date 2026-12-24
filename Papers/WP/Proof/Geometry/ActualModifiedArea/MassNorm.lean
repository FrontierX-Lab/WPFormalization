import Papers.WP.Proof.Geometry.ActualModifiedArea.Measure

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

/-- The actual added area is controlled by the COMPLETE original inverse
waist sum, each unoriented class once; no multiplicity is discarded. -/
theorem selected_added_area_bound:
    selectedAddedMeasure C univ≤
      ENNReal.ofReal ((100*collarB^2)*(∑c∈sourceShortClasses C,(Classes.length C.lift.group c)⁻¹)):=by
  have h:=actual_finite_added_area (sourceShortClasses C) C.lift.group collarB collarB_positive
    (classDeck C.lift.group) (classDeck_hyperbolic C.lift.group)
    (fun c=> Real.arsinh (1/Real.sinh (translationLength (classDeck C.lift.group c)/2)))
  simpa only [selectedAddedMeasure,classDeck_length] using h

/-- Actual area upper estimate before WP averaging. The RHS uses the
old source's total area and original short inverse lengths, not new fields. -/
theorem modified_area_upper:
    filledModifiedMeasure C univ≤ OrbitSurface.area C.lift.group univ+
      ENNReal.ofReal ((100*collarB^2)*(∑c∈sourceShortClasses C,(Classes.length C.lift.group c)⁻¹)):=by
  rw [filled_modified_mass,modifiedOldMeasure,Measure.add_apply]
  exact add_le_add ((regularizedMeasure_le_original C normInnerCut normInnerCut_pos (normInnerCut_le_outer.trans (by norm_num))) univ)
    (selected_added_area_bound C)

lemma modified_area_finite:filledModifiedMeasure C univ≠⊤:=by
  apply ne_of_lt
  apply lt_of_le_of_lt (modified_area_upper C)
  exact ENNReal.add_lt_top.mpr ⟨lt_top_iff_ne_top.mpr (source_actual_area_finite C),ENNReal.ofReal_lt_top⟩

/-- The original uniform norm comparison survives the ACTUAL collar
inflation. SAME original function/form and sole filled extension; no desired
norm inequality or spectral/minmax conclusion is supplied as a field. -/
theorem actual_modified_norm_control
    (hG:PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    (f:ActualPDE.Surface C.lift.group→ℂ)
    (hf:ActualPDE.IsSmoothSquareIntegrable C.lift.group f):
    (∫⁻x,ENNReal.ofReal (‖f x‖^2) ∂OrbitSurface.area C.lift.group)≤
      9*(∫⁻x,ENNReal.ofReal (‖extendFunction C f x‖^2) ∂filledModifiedMeasure C)+
      8*WP.V5.DenseSpectral.ActualDualEnergy.energy C.lift.group hG (hf.2.toLp f):=by
  apply (actual_filled_cusp_norm_control C hG f hf).trans
  gcongr
  exact filled_cusp_measure_le_modified C
end WP.V5.Spectral.ModifiedArea
