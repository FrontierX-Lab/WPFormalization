import Papers.WP.Proof.Local.GenuineCutModuli.OriginalAdaptedInheritedCuffPlacement
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalOrientedCuffTwistCovariance
import Papers.WP.Proof.Local.GenuineCutModuli.MarkedReferenceLengths
import Papers.WP.Proof.Local.GenuineCutModuli.OriginalReferenceCoverLengths
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalChamberSpectatorLengths

/-! The selected measured parent pants chart gives the same full marked
measure in the original zero-cusp-length identification. -/

noncomputable section
set_option autoImplicit false
set_option Elab.async false

open MeasureTheory
open scoped MatrixGroups

namespace WP.V5.GenuineChildCut

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.CutTree WP.V5.Local.Statements WP.V5.Local.CoreMarking
open WP.V5.BoundaryRelabelProposal

variable {R : CofiniteSurfaceGroup} {g n : ℕ}
  {P : PeripheralSystem R.val n} (E : ReferencePants R P g)
  (A : MeasurablePhysicalFNCoordinates E (fun _ => 0))
  (Z : BorderedWP.ZeroSliceIdentification P)

/-- The actual positive measured parent chart on the original marked carrier. -/
def originalAdaptedParentCoordinates : MarkedClass P ≃ᵐ PositiveFNDomain g n :=
  Z.marked.symm.toMeasurableEquiv.trans A.chart

/-- The original adapted parent chart uses the existing marked measure
on the very same original marked carrier. -/
theorem originalAdaptedParentCoordinates_measurePreserving (μ : Measure (MarkedClass P))
    (hμ : A.measure.map Z.marked = μ) :
    MeasurePreserving (originalAdaptedParentCoordinates E A Z) μ (positiveCoordinateMeasure g n) := by
  let C := originalAdaptedParentCoordinates E A Z
  refine ⟨C.measurable,?_⟩
  rw [←hμ,Measure.map_map C.measurable Z.marked.continuous.measurable]
  have hComp : (C : MarkedClass P → PositiveFNDomain g n) ∘ Z.marked = A.chart := by
    funext p
    change A.chart (Z.marked.symm (Z.marked p)) = A.chart p
    rw [Z.marked.symm_apply_apply]
  rw [hComp]
  change ((positiveCoordinateMeasure g n).map A.chart.symm).map A.chart = _
  rw [Measure.map_map A.chart.measurable A.chart.symm.measurable]
  rw [show (A.chart : _ → _) ∘ A.chart.symm = id from funext A.chart.apply_symm_apply,Measure.map_id]

/-- The actual physical length used in the unfolded window is exactly
the length coordinate of the measured chart at the same complete point. -/
theorem original_adapted_parent_coordinates_complete_length
    (i : Fin (pantsDimension g n)) (p : MarkedClass P) :
    originalCompleteMarkedLength (E.axis i).deck p =
      (originalAdaptedParentCoordinates E A Z p).val.1 i := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (Z.marked.symm p)
  have h : BorderedWP.toMarkedClass ρ = Z.marked.symm p := hρ
  have hr : Z.marked (BorderedWP.toMarkedClass ρ) = p :=
    (congrArg Z.marked h).trans (Z.marked.apply_symm_apply p)
  change originalCompleteMarkedLength (E.axis i).deck p = (A.chart (Z.marked.symm p)).val.1 i
  rw [←hr,Z.marked.symm_apply_apply,A.actualLength,Z.marked_rep]
  rfl

/-- A same-class native representative used in the original marked
child readout has the same length as this physical parent cuff. -/
theorem original_adapted_parent_coordinates_reference_length
    (i : Fin (pantsDimension g n)) (a : PSLAxis R.val)
    (ha : pslConjugateOrInverse (E.axis i).deck a.deck) (p : MarkedClass P) :
    markedReferencePhysicalLength Z a.deck p =
      (originalAdaptedParentCoordinates E A Z p).val.1 i := by
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (Z.marked.symm p)
  have h : BorderedWP.toMarkedClass ρ = Z.marked.symm p := hρ
  have hr : Z.marked (BorderedWP.toMarkedClass ρ) = p :=
    (congrArg Z.marked h).trans (Z.marked.apply_symm_apply p)
  change markedReferencePhysicalLength Z a.deck p = (A.chart (Z.marked.symm p)).val.1 i
  rw [←hr,markedReferencePhysicalLength_zero_rep,Z.marked.symm_apply_apply,A.actualLength]
  exact markedPhysicalLength_eq_of_signed_conjugate ρ.val ha

variable (Aut : GeometricMarkingGroup P)
  (C : WPSource.InversePrecompositionAction P Aut)
  (B : BorderedWP.InversePrecompositionAction P (fun _ => 0) Aut)

/-- The zero-slice identification preserves the actual inverse
precomposition action because its representatives have the same holonomy. -/
theorem original_zero_slice_marked_move (k : MappingClass P Aut)
    (p : BorderedWP.MarkedClass P (fun _ => 0)) :
    Z.marked (BorderedWP.move P _ B k p) = WPSource.move P C k (Z.marked p) := by
  let := Aut.inner_normal
  obtain ⟨f,hf⟩ := QuotientGroup.mk_surjective k
  have hClass : mappingClassOf P Aut f = k := hf
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep p
  have hp : BorderedWP.toMarkedClass ρ = p := hρ
  rw [←hClass,←hp,Z.marked_rep]
  rw [BorderedWP.move,B.on_representatives,WPSource.move,C.on_representatives,Z.marked_rep]
  rfl

/-- The measured adapted parent chart represents the original action
by its same zero-slice action on the same physical coordinates. -/
theorem original_adapted_parent_marked_move_coordinate (k : MappingClass P Aut) (p : MarkedClass P) :
    originalAdaptedParentCoordinates E A Z (WPSource.move P C k p) =
      A.chart (BorderedWP.move P _ B k (Z.marked.symm p)) := by
  change A.chart (Z.marked.symm (WPSource.move P C k p)) = _
  apply congrArg A.chart
  apply Z.marked.injective
  rw [Z.marked.apply_symm_apply,original_zero_slice_marked_move Z Aut C B,Z.marked.apply_symm_apply]

include B in
/-- The global marked action commutes with each retained real physical
twist, in the identical measured parent coordinates. -/
theorem original_adapted_parent_action_commutes_retained {r : ℕ}
    (j : Fin r ↪ Fin (pantsDimension g n))
    (k : referenceOrderedOrientedStabilizer Aut (fun i => E.axis (j i)))
    (i : Fin r) (p : PositiveFNDomain g n) (t : ℝ) :
    let e := originalAdaptedParentCoordinates E A Z
    e (WPSource.move P C k.val.val (e.symm (borderedFNTwistCoordinate (j i) p t))) =
      borderedFNTwistCoordinate (j i) (e (WPSource.move P C k.val.val (e.symm p))) t := by
  intro e
  obtain ⟨f,hf,hWord⟩ := exists_original_oriented_cut_based_representative P Aut (fun i => E.axis (j i)) k⁻¹
  have hf' : mappingClassOf P Aut f⁻¹ = k.val.val := by
    rw [map_inv,hf]
    change (k.val.val⁻¹)⁻¹ = k.val.val
    exact inv_inv _
  obtain ⟨d,hd⟩ := hWord i
  simp only [e,original_adapted_parent_marked_move_coordinate E A Z Aut C B]
  change A.chart (BorderedWP.move P _ B k.val.val (Z.marked.symm
      (Z.marked (A.chart.symm (borderedFNTwistCoordinate (j i) p t))))) =
    borderedFNTwistCoordinate (j i) (A.chart (BorderedWP.move P _ B k.val.val
      (Z.marked.symm (Z.marked (A.chart.symm p))))) t
  simp only [Z.marked.symm_apply_apply]
  rw [←hf']
  have h := original_oriented_marking_commutes_physical_twist E A Aut B (j i) f d hd (A.chart.symm p) t
  simpa only [A.chart.apply_symm_apply] using h

include B in
/-- The same oriented original action preserves the actual physical
length assigned to each retained cuff. -/
theorem original_adapted_parent_action_preserves_retained_length {r : ℕ}
    (j : Fin r ↪ Fin (pantsDimension g n))
    (k : referenceOrderedOrientedStabilizer Aut (fun i => E.axis (j i)))
    (i : Fin r) (p : MarkedClass P) :
    let e := originalAdaptedParentCoordinates E A Z
    (e (WPSource.move P C k.val.val p)).val.1 (j i) = (e p).val.1 (j i) := by
  intro e
  obtain ⟨f,hf,hWord⟩ := exists_original_oriented_cut_based_representative P Aut (fun i => E.axis (j i)) k⁻¹
  have hf' : mappingClassOf P Aut f⁻¹ = k.val.val := by
    rw [map_inv,hf]
    change (k.val.val⁻¹)⁻¹ = k.val.val
    exact inv_inv _
  obtain ⟨d,hd⟩ := hWord i
  obtain ⟨ρ,hρ⟩ := Quot.exists_rep (Z.marked.symm p)
  have hr : BorderedWP.toMarkedClass ρ = Z.marked.symm p := hρ
  change (originalAdaptedParentCoordinates E A Z (WPSource.move P C k.val.val p)).val.1 (j i) =
    (A.chart (Z.marked.symm p)).val.1 (j i)
  rw [original_adapted_parent_marked_move_coordinate E A Z Aut C B,←hf',←hr,
    BorderedWP.move,B.on_representatives,A.actualLength,A.actualLength]
  change physicalLength (ρ.val.hom (f.val (E.axis (j i)).deck)) =
    physicalLength (ρ.val.hom (E.axis (j i)).deck)
  rw [hd,map_mul,map_mul,map_inv,physicalLength_conjugate]

end WP.V5.GenuineChildCut
