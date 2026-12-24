import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeReadoutInjective
import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeCornerPairing

/-! The order of the original vertical and spatial steps determines
the marked plane tree through its actual shape and mark readouts. -/

set_option autoImplicit false

namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation

open DyckStep

/-- The genuine contour step and both of its integer labels. -/
def planeSpatialNumericVisit (e : SpatialPlaneContourVisit) : DyckStep × ℤ × ℤ :=
  (e.visit.step,e.sourceLabel,e.targetLabel)

private def numericUpIncrement (e : DyckStep × ℤ × ℤ) : Option ℤ :=
  match e.1 with
  | U => some (e.2.2 - e.2.1)
  | D => none

/-- The opposite original visit starts at the same addressed vertex
as the end of the present visit, with the same integer label. -/
theorem planeSpatialContour_targetLabel_eq_opposite_sourceLabel (t : BinaryTree (Fin 3)) (z : ℤ)
    (i : PlaneSpatialRank t z) :
    ((originalPlaneSpatialContour t z).get i).targetLabel =
      ((originalPlaneSpatialContour t z).get (planeSpatialOpposite t z i)).sourceLabel := by
  let l := originalPlaneSpatialContour t z
  let a := l.get i
  let b := l.get (planeSpatialOpposite t z i)
  have ha := (originalPlaneSpatialContour_address_labels t z a (List.get_mem _ _)).2
  have hb := (originalPlaneSpatialContour_address_labels t z b (List.get_mem _ _)).1
  have he := congrArg PlaneContourVisit.source (planeSpatialOpposite_visit t z i)
  change b.visit.source = a.visit.target at he
  rw [he] at hb
  exact Option.some.inj (ha.symm.trans hb)

theorem planeSpatialContour_first_sourceLabel_zero (t : BinaryTree (Fin 3))
    (h : 0 < (originalPlaneSpatialContour t 0).length) :
    ((originalPlaneSpatialContour t 0).get ⟨0,h⟩).sourceLabel = 0 := by
  cases t with
  | nil => simp [originalPlaneSpatialContour] at h
  | node m child siblings => rfl

/-- Retaining the original vertical steps and label increments
already determines the exact unrestricted marked tree. -/
theorem originalPlaneSpatialNumericContour_input_injective (n : ℕ) :
    Function.Injective (fun q : PlaneLabelledTree n =>
      (originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).map planeSpatialNumericVisit) := by
  intro q q' h
  have hs := congrArg (fun l : List (DyckStep × ℤ × ℤ) => l.map Prod.fst) h
  have hm := congrArg (fun l : List (DyckStep × ℤ × ℤ) => l.filterMap numericUpIncrement) h
  change ((originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).map planeSpatialNumericVisit).map
    Prod.fst = ((originalPlaneSpatialContour (originalPlaneSpatialTree q') 0).map planeSpatialNumericVisit).map
      Prod.fst at hs
  change ((originalPlaneSpatialContour (originalPlaneSpatialTree q) 0).map planeSpatialNumericVisit).filterMap
    numericUpIncrement =
      ((originalPlaneSpatialContour (originalPlaneSpatialTree q') 0).map planeSpatialNumericVisit).filterMap
        numericUpIncrement at hm
  rw [List.map_map,List.map_map,show Prod.fst ∘ planeSpatialNumericVisit = (fun d => d.visit.step) from rfl,
    originalPlaneSpatialContour_shape_readout q,originalPlaneSpatialContour_shape_readout q'] at hs
  rw [List.filterMap_map,List.filterMap_map,show numericUpIncrement ∘ planeSpatialNumericVisit =
    originalPlaneUpIncrement from rfl,originalPlaneSpatialContour_mark_readout q,
    originalPlaneSpatialContour_mark_readout q'] at hm
  apply Prod.ext
  · exact Subtype.ext (DyckWord.ext hs)
  · have hMarks := List.ofFn_injective hm
    funext i
    apply Fin.ext
    have he := congrFun hMarks i
    omega

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation
