import Papers.WP.Proof.Local.GenuineCutModuli.CutFNCoordinateMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasurablePhysicalCuffMeasure

/-! A measured adapted chart on the original complete zero face gives
the exact independent edge and child factors of the original marked WP measure. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false
set_option quotPrecheck false
set_option maxHeartbeats 600000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.GenuineChildCut

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.Joint WP.V5.Local.Statements
open WP.V5.BoundaryRelabelProposal

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  {W : ClassicalWPSource SB} (J : ClassicalBorderedSlices W)
  {g n r : ℕ} (hg : Stable g n)

local notation "S" => W.typeData g n hg
local notation "Z" => (J.typeSource g n hg).family.zero
local notation "P" => (S).referencePeripheral
local notation "R" => (S).reference

/-- Read a measured adapted parent chart on the original complete marked
space via the actual zero-face holonomy identification. -/
def completeMeasuredAdaptedPantsChart {E : ReferencePants (R) P g}
    (C : MeasurablePhysicalFNCoordinates E (fun _ => 0)) :
    MarkedClass P ≃ᵐ PositiveFNDomain g n :=
  (Z).marked.symm.toMeasurableEquiv.trans C.chart

theorem map_completeMeasuredAdaptedPantsChart {E : ReferencePants (R) P g}
    (C : MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (hC : C.measure.map (Z).marked = markedFNMeasure (S).fn) :
    (markedFNMeasure (S).fn).map (completeMeasuredAdaptedPantsChart J hg C) =
      positiveCoordinateMeasure g n := by
  let T := completeMeasuredAdaptedPantsChart J hg C
  let ν := positiveCoordinateMeasure g n
  rw [← hC,Measure.map_map T.measurable (Z).marked.continuous.measurable]
  change (ν.map C.chart.symm).map ((T : MarkedClass P → PositiveFNDomain g n) ∘ (Z).marked) = ν
  rw [Measure.map_map (T.measurable.comp (Z).marked.continuous.measurable) C.chart.symm.measurable]
  have h : ((T : MarkedClass P → PositiveFNDomain g n) ∘ (Z).marked) ∘ C.chart.symm = id := by
    funext x
    change C.chart ((Z).marked.symm ((Z).marked (C.chart.symm x))) = x
    rw [(Z).marked.symm_apply_apply,C.chart.apply_symm_apply]
  rw [h,Measure.map_id]

/-- The original full marked measure, in the selected actual parent chart,
has ordinary product edge lengths and twists and the individual child factors. -/
theorem map_original_measured_cutFNCoordinates
    (D : MulticurveCutData n r) {E : ReferencePants (R) P g}
    (C : MeasurablePhysicalFNCoordinates E (fun _ => 0))
    (hC : C.measure.map (Z).marked = markedFNMeasure (S).fn)
    (slot : Fin (pantsDimension g n) ≃ Fin r ⊕ CutFNChildSlot D) :
    (markedFNMeasure (S).fn).map (fun y =>
        cutFNCoordinates D slot ((completeMeasuredAdaptedPantsChart J hg C) y).val) =
      (((volume : Measure (Fin r → ℝ)).restrict {x | ∀ i, 0 < x i}).prod volume).prod
        (Measure.pi (fun c => fnCoordinateMeasure (D.genus c) (D.boundaryCount c))) := by
  let T := completeMeasuredAdaptedPantsChart J hg C
  let f (x : PositiveFNDomain g n) := cutFNCoordinates D slot x.val
  have hf : Measurable f := (cutFNCoordinates_measurePreserving D slot).measurable.comp measurable_subtype_coe
  change (markedFNMeasure (S).fn).map (f ∘ T) = _
  rw [← Measure.map_map hf T.measurable, map_completeMeasuredAdaptedPantsChart J hg C hC]
  exact map_positiveCoordinateMeasure_cutFNCoordinates D slot

end WP.V5.GenuineChildCut
