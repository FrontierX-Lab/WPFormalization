import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCommonCuffMeasurableCovariance
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualBorderedMarkingAction

/-! An actual geometric marking comparing two physical pants charts
transports their full marked measures using the same directed twists. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.WPSource WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.Local.CoreMarking (physicalLength_inv)

variable {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
  {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}

private theorem measured_marked_cuff_covariance
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L)
    (C₁ : MeasurablePhysicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (i j : Fin (pantsDimension g n))
    (hTrace : (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis i)) :
    let H := (C₀.chart.symm.trans (r.markedHomeomorph P L).toMeasurableEquiv).trans C₁.chart
    (∀ p : PositiveFNDomain g n, (H p).val.1 j = p.val.1 i) ∧
    (∀ (p : PositiveFNDomain g n) (t : ℝ),
      H (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate j (H p) t) := by
  intro H
  obtain ⟨r',s,hs,hDeck,hWall,hRebase⟩ := original_marked_comparison_rebase_at_cuff l
    (E.axis j) (D.axis i) (E.simple j) (D.simple i) r hTrace
  have hRead (ρ : BorderedWP.MarkedRepresentation P L) :
      H (C₀.chart (BorderedWP.toMarkedClass ρ)) =
        C₁.chart (BorderedWP.toMarkedClass (r'.move P L ρ)) := by
    change C₁.chart (r.markedHomeomorph P L
      (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass ρ)))) =
      C₁.chart (r'.markedHomeomorph P L (BorderedWP.toMarkedClass ρ))
    rw [C₀.chart.symm_apply_apply,hRebase L]
  have hRep (p : PositiveFNDomain g n) :
      ∃ ρ : BorderedWP.MarkedRepresentation P L, C₀.chart (BorderedWP.toMarkedClass ρ) = p := by
    obtain ⟨ρ,hρ⟩ := Quot.exists_rep (C₀.chart.symm p)
    exact ⟨ρ,(congrArg C₀.chart hρ).trans (C₀.chart.apply_symm_apply p)⟩
  constructor
  · intro p
    obtain ⟨ρ,rfl⟩ := hRep p
    rw [hRead,C₁.actualLength,C₀.actualLength]
    change physicalLength (ρ.val.hom (r'.deck (E.axis j).deck)) = _
    rcases hs with h | h
    · rw [hDeck,h,zpow_one]
    · rw [hDeck,h,zpow_neg_one,map_inv,physicalLength_inv]
  · intro p t
    obtain ⟨ρ,rfl⟩ := hRep p
    obtain ⟨τ,hTwist⟩ := C₀.physicalTwists ρ i t
    obtain ⟨η,hClass,hEta⟩ := original_bordered_transport_actual_physical_twist r' i j hWall
      s hs hDeck ρ τ t hTwist
    rw [←C₀.actualTwist _ _ _ _ hTwist,hRead,hRead,←hClass,C₁.actualTwist _ _ _ _ hEta]

/-- The actual marking carries the physical coordinate measure of one
measurable pants chart to that of the matched original chart. -/
theorem actual_marking_maps_measured_cuff_chart_measure
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L)
    (C₁ : MeasurablePhysicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (e : Equiv.Perm (Fin (pantsDimension g n)))
    (hTrace : ∀ j, (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis (e j))) :
    MeasurePreserving (r.markedHomeomorph P L) C₀.measure C₁.measure := by
  let H := (C₀.chart.symm.trans (r.markedHomeomorph P L).toMeasurableEquiv).trans C₁.chart
  have hH : MeasurePreserving H (positiveCoordinateMeasure g n)
      (positiveCoordinateMeasure g n) := by
    refine positiveCoordinateMeasure_preserved_of_signed_measurable_cuffs H e (fun _ => 1)
      (fun _ => Or.inl rfl) ?_ ?_
    · intro p
      funext j
      exact (measured_marked_cuff_covariance l C₀ C₁ r (e j) j (hTrace j)).1 p
    · intro p i t
      have h := (measured_marked_cuff_covariance l C₀ C₁ r (e (e.symm i)) (e.symm i)
        (hTrace (e.symm i))).2 p t
      rw [e.apply_symm_apply] at h
      simpa only [one_mul] using h
  refine ⟨(r.markedHomeomorph P L).continuous.measurable,?_⟩
  have hComp : (C₁.chart.symm : PositiveFNDomain g n → BorderedWP.MarkedClass P (L ∘ σ)) ∘ H =
      (r.markedHomeomorph P L) ∘ C₀.chart.symm := by
    funext p
    change C₁.chart.symm (C₁.chart (r.markedHomeomorph P L (C₀.chart.symm p))) = _
    exact C₁.chart.symm_apply_apply _
  rw [MeasurablePhysicalFNCoordinates.measure,MeasurablePhysicalFNCoordinates.measure,
    Measure.map_map (r.markedHomeomorph P L).continuous.measurable C₀.chart.symm.measurable,
    ←hComp,←Measure.map_map C₁.chart.symm.measurable H.measurable,hH.map_eq]

/-- A measured chart for the actual marking image of the original full
cuff system proves that mapping class preserves the same marked WP measure. -/
theorem actual_markedFNMeasure_invariant_of_measured_cuff_image
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : BorderedWP.ClassicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (hMeasure : C₁.measure = BorderedWP.markedFNMeasure C₀)
    (M : GeometricMarkingGroup P) (a : M.geometricAut)
    (r : PeripheralRelabelling P (Equiv.refl (Fin n))) (ha : r.deck = a.val)
    (e : Equiv.Perm (Fin (pantsDimension g n)))
    (hTrace : ∀ j, (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis (e j))) :
    let B := BorderedWP.actualBorderedInversePrecompositionAction P L M
    MeasurePreserving (BorderedWP.move P L B (mappingClassOf P M a⁻¹))
      (BorderedWP.markedFNMeasure C₀) (BorderedWP.markedFNMeasure C₀) := by
  intro B
  have h := actual_marking_maps_measured_cuff_chart_measure l (.ofClassical C₀) C₁ r e hTrace
  have he : BorderedWP.move P L B (mappingClassOf P M a⁻¹) = r.markedHomeomorph P L := by
    funext q
    obtain ⟨ρ,rfl⟩ := Quot.exists_rep q
    change B.action.smul (mappingClassOf P M a⁻¹) (BorderedWP.toMarkedClass ρ) = _
    rw [B.on_representatives]
    apply congrArg BorderedWP.toMarkedClass
    apply Subtype.ext
    change (⟨ρ.val.hom.comp a.val.toMonoidHom⟩ : Representation R) =
      ⟨ρ.val.hom.comp r.deck.toMonoidHom⟩
    rw [ha]
  rw [he]
  simpa only [MeasurablePhysicalFNCoordinates.measure_ofClassical, hMeasure] using h

end WP.V5.BoundaryRelabelProposal
