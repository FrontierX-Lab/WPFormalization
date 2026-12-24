import Papers.WP.Proof.Geometry.ActualGlobalCollarFactor.Factor

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.GlobalCollarFactor
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops
open WP.V5.Spectral.ShortCollarSelection WP.V5.Spectral.CollarInflation
open WP.V5.Spectral.RelativeCollar WP.V5.Spectral.ModifiedArea
open WP.V5.Stage1.FermiCollar Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Every actual short class occurs once in both the original physical
measure sum and the smooth quotient density. -/
theorem selected_added_measure_eq_global_density :
    selectedAddedMeasure C = (OrbitSurface.area C.lift.group).withDensity
      (fun q => ENNReal.ofReal (globalFactor C q - 1)) := by
  classical
  have hid : ∀q : OrbitSurface C.lift.group,
      ENNReal.ofReal (globalFactor C q-1) =
        ∑ c ∈ sourceShortClasses C, ENNReal.ofReal (relativeFactor C c q-1) := by
    intro q
    simp only [globalFactor,add_sub_cancel_left]
    exact ENNReal.ofReal_sum_of_nonneg (fun c _ => sub_nonneg.mpr (relativeFactor_ge_one C c q))
  have hsum : selectedAddedMeasure C = ∑ c ∈ sourceShortClasses C,
      (OrbitSurface.area C.lift.group).withDensity (fun q => ENNReal.ofReal (relativeFactor C c q-1)) := by
    apply Finset.sum_congr rfl
    intro c hc
    exact original_class_added_measure_eq_density C c
      ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc)
  rw [hsum]
  ext t ht
  rw [Measure.finsetSum_apply,withDensity_apply _ ht]
  simp_rw [hid]
  rw [lintegral_finsetSum]
  · apply Finset.sum_congr rfl
    intro c _
    exact withDensity_apply _ ht
  · intro c hc
    exact ((relativeFactor_continuous C c
      ((mem_allShortClasses C.lift.group (source_actual_area_finite C) c).mp hc)).sub continuous_const).measurable.ennreal_ofReal

/-- The actual global collar multiplier realizes the complete added
physical area on the same quotient, with its old area retained once. -/
theorem original_plus_selected_eq_global_density :
    OrbitSurface.area C.lift.group + selectedAddedMeasure C =
      (OrbitSurface.area C.lift.group).withDensity (fun q => ENNReal.ofReal (globalFactor C q)) := by
  rw [selected_added_measure_eq_global_density C]
  have hid : (fun q : OrbitSurface C.lift.group => ENNReal.ofReal (globalFactor C q)) =
      (1 : OrbitSurface C.lift.group → ℝ≥0∞) +
        (fun q => ENNReal.ofReal (globalFactor C q-1)) := by
    funext q
    have hp := sub_nonneg.mpr (globalFactor_ge_one C q)
    change ENNReal.ofReal (globalFactor C q) = 1 + ENNReal.ofReal (globalFactor C q-1)
    calc
      _ = ENNReal.ofReal (1+(globalFactor C q-1)) := congrArg ENNReal.ofReal (by ring)
      _ = _ := by rw [ENNReal.ofReal_add (show (0:ℝ) ≤ 1 by norm_num) hp,ENNReal.ofReal_one]
  rw [hid,withDensity_add_left (f := (1 : OrbitSurface C.lift.group → ℝ≥0∞)) (by fun_prop),withDensity_one]
end WP.V5.Spectral.GlobalCollarFactor
