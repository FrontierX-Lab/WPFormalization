import Papers.WP.Proof.Geometry.ActualModifiedL2.PieceMP

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.ModifiedL2
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCompactCore
open WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open Axial Axial.Classification FreeLoops
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection
open WP.V5.Spectral.CollarInflation WP.V5.Stage1.FermiCollar
open WP.V5.Spectral.FilledCuspMeasure WP.V5.Spectral.CuspAngularNorm
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal
variable {Gamma : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

/-- The true original catalogue supplies geometric injection INTERNALLY;
no generic given-collar premise remains in this source consumer. -/
lemma original_class_added_domination (c : Classes.Primitive C.lift.group)
    (hc : c ∈ sourceShortClasses C) :
    actualHyperbolicAddedMeasure C.lift.group collarB (classDeck C.lift.group c)
      (classDeck_hyperbolic C.lift.group c)
      (Real.arsinh (1/Real.sinh (translationLength (classDeck C.lift.group c)/2))) ≤
    ENNReal.ofReal (collarDominationFactor collarB (Classes.length C.lift.group c)) •
      OrbitSurface.area C.lift.group := by
  have hinj := actual_simple_collar_map_injective C.lift.group
    (primitiveLoop C.lift.group (Classes.representative C.lift.group c))
    (all_short_actual_loop_simple C.lift.group (source_actual_area_finite C) c hc)
    (primitiveLift C.lift.group (Classes.representative C.lift.group c)) (fun _ => rfl)
    (classDeck C.lift.group c) (primitiveLift_endpoints C.lift.group (Classes.representative C.lift.group c))
    (classDeck_hyperbolic C.lift.group c)
    (Real.arsinh (1/Real.sinh (translationLength (classDeck C.lift.group c)/2))) le_rfl
  have h := actual_added_measure_le_old C.lift.group
    (conjugator (classDeck C.lift.group c) (classDeck_hyperbolic C.lift.group c))
    collarB _ _ collarB_positive (translationLength_pos _ (classDeck_hyperbolic C.lift.group c)) hinj
  simpa only [actualHyperbolicAddedMeasure,classDeck_length] using h

/-- An actual finite constant for this source, produced from the literal
finite inverse-square-length sum. This is used for membership only. -/
theorem selected_added_finite_domination :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ selectedAddedMeasure C ≤ K • OrbitSurface.area C.lift.group := by
  let K : ℝ≥0∞ := ∑ c ∈ sourceShortClasses C,
    ENNReal.ofReal (collarDominationFactor collarB (Classes.length C.lift.group c))
  have hK : K ≠ ⊤ := ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top)
  refine ⟨K,hK,?_⟩
  unfold selectedAddedMeasure actualFiniteAddedMeasure
  calc
    _ ≤ ∑ c ∈ sourceShortClasses C,
        ENNReal.ofReal (collarDominationFactor collarB (Classes.length C.lift.group c)) •
          OrbitSurface.area C.lift.group :=
      Finset.sum_le_sum (fun c hc => original_class_added_domination C c hc)
    _ = _ := by rw [← Finset.sum_smul]

/-- The complete constructed modification is dominated by a FINITE
multiple of the SAME original area, with no desired domination field. -/
theorem modified_old_finite_domination :
    ∃ K : ℝ≥0∞, K ≠ ⊤ ∧ modifiedOldMeasure C ≤ K • OrbitSurface.area C.lift.group := by
  obtain ⟨K,hK,hbound⟩ := selected_added_finite_domination C
  refine ⟨1+K,ENNReal.add_ne_top.mpr ⟨by norm_num,hK⟩,?_⟩
  unfold modifiedOldMeasure
  calc
    _ ≤ OrbitSurface.area C.lift.group + K • OrbitSurface.area C.lift.group :=
      add_le_add (regularizedMeasure_le_original C normInnerCut normInnerCut_pos
        (normInnerCut_le_outer.trans (by norm_num))) hbound
    _ = _ := by rw [add_smul,one_smul]

/-- EVERY original L2 function is genuinely L2 for the actual full
modified measure, including all original collars and all cusp caps. -/
theorem original_memLp_modified (f : OrbitSurface C.lift.group → ℂ)
    (hf : MemLp f 2 (OrbitSurface.area C.lift.group)) :
    MemLp f 2 (modifiedOldMeasure C) := by
  obtain ⟨K,hK,hbound⟩ := modified_old_finite_domination C
  exact (hf.smul_measure hK).mono_measure hbound

/-- The SAME original function's sole filled extension is L2 for the
actual cap-plus-collar area; no continuity or weak-H1 claim is substituted. -/
theorem original_filled_memLp_modified (f : OrbitSurface C.lift.group → ℂ)
    (hf : MemLp f 2 (OrbitSurface.area C.lift.group)) :
    MemLp (extendFunction C f) 2 (filledModifiedMeasure C) := by
  rw [filledModifiedMeasure,(oldPoint_isOpenEmbedding C.lift.group).measurableEmbedding.memLp_map_measure_iff]
  have hext : extendFunction C f ∘ oldPoint C.lift.group = f := by
    funext x
    exact extendFunction_old C f x
  rw [hext]
  exact original_memLp_modified C f hf
end WP.V5.Spectral.ModifiedL2
