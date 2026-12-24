import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualSameChamberSwapOriginalMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalCommonCuffMeasurableCovariance

/-! Same-pants transpositions act on the actual original WP measure
also after measurable elementary changes of the physical cuff chart. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 1100000

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource WP.V5.Local.WPSource
open WP.V5.Local.MarkedReference WP.V5.Spectral.ActualCuspCountProof WP.V5.Stage1.CoherentLift
open WP.V5.Local.CoreMarking (physicalLength_inv)
open WP.Geometry.HyperbolicModel.FiniteCut.GlobalFactory WP.Geometry.HyperbolicModel.FiniteCut.MarkedCut

/-- An actual oriented comparison preserving the native common cuff
traces preserves the product measure on measurable physical charts. -/
theorem original_measurable_marked_measure_preserved_of_common_cuff_traces
    {R : CofiniteSurfaceGroup} {g n : ℕ} {P : PeripheralSystem R.val n}
    {D E : ReferencePants R P g} {L : Fin n → ℝ} {σ : Equiv.Perm (Fin n)}
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L)
    (C₁ : MeasurablePhysicalFNCoordinates E (L ∘ σ))
    (r : PeripheralRelabelling P σ) (e : Equiv.Perm (Fin (pantsDimension g n)))
    (hTrace : ∀ j, (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis (e j))) :
    MeasurePreserving (r.markedHomeomorph P L) C₀.measure C₁.measure := by
  classical
  choose f s hs hDeck hWall hMarked using fun j =>
    original_marked_comparison_rebase_at_cuff l (E.axis j) (D.axis (e j))
      (E.simple j) (D.simple (e j)) r (hTrace j)
  let T := (r.markedHomeomorph P L).toMeasurableEquiv
  let F := (C₀.chart.symm.trans T).trans C₁.chart
  have hRep (p : PositiveFNDomain g n) : ∃ rho : BorderedWP.MarkedRepresentation P L,
      C₀.chart (BorderedWP.toMarkedClass rho) = p := by
    obtain ⟨rho,h⟩ := Quot.exists_rep (C₀.chart.symm p)
    exact ⟨rho,(congrArg C₀.chart h).trans (C₀.chart.apply_symm_apply p)⟩
  have hPoint (j : Fin (pantsDimension g n)) (rho : BorderedWP.MarkedRepresentation P L) :
      F (C₀.chart (BorderedWP.toMarkedClass rho)) =
      C₁.chart (BorderedWP.toMarkedClass ((f j).move P L rho)) := by
    change C₁.chart (r.markedHomeomorph P L (C₀.chart.symm (C₀.chart (BorderedWP.toMarkedClass rho)))) = _
    rw [C₀.chart.symm_apply_apply]
    exact congrArg C₁.chart (congrArg (fun h => h (BorderedWP.toMarkedClass rho)) (hMarked j L)).symm
  have hLen (p : PositiveFNDomain g n) (j : Fin (pantsDimension g n)) :
      (F p).val.1 j = p.val.1 (e j) := by
    obtain ⟨rho,rfl⟩ := hRep p
    rw [hPoint j,C₁.actualLength,C₀.actualLength]
    change physicalLength (rho.val.hom ((f j).deck (E.axis j).deck)) = _
    rcases hs j with h | h
    · rw [hDeck,h,zpow_one]
    · rw [hDeck,h,zpow_neg_one,map_inv,physicalLength_inv]
  have hTw (p : PositiveFNDomain g n) (i : Fin (pantsDimension g n)) (t : ℝ) :
      F (borderedFNTwistCoordinate i p t) = borderedFNTwistCoordinate (e.symm i) (F p) t := by
    obtain ⟨rho,rfl⟩ := hRep p
    let j := e.symm i
    have hE : e j = i := e.apply_symm_apply i
    obtain ⟨tau,hTau⟩ := C₀.physicalTwists rho (e j) t
    obtain ⟨eta,hEta,hP⟩ := original_bordered_transport_actual_physical_twist (f j) (e j) j
      (hWall j) (s j) (hs j) (hDeck j) rho tau t hTau
    rw [←hE,←C₀.actualTwist rho tau (e j) t hTau,hPoint j,hPoint j,←hEta]
    rw [e.symm_apply_apply]
    exact C₁.actualTwist _ _ _ _ hP
  have hF : MeasurePreserving F (positiveCoordinateMeasure g n) (positiveCoordinateMeasure g n) := by
    refine positiveCoordinateMeasure_preserved_of_signed_measurable_cuffs
      F e (fun _ => 1) (fun _ => Or.inl rfl) (fun p => funext (hLen p)) ?_
    intro p i t
    simpa only [one_mul] using hTw p i t
  refine ⟨T.measurable,?_⟩
  change Measure.map T C₀.measure = C₁.measure
  have hComp : T ∘ C₀.chart.symm = C₁.chart.symm ∘ F := by
    funext p
    exact (C₁.chart.symm_apply_apply _).symm
  rw [MeasurablePhysicalFNCoordinates.measure,MeasurablePhysicalFNCoordinates.measure,
    Measure.map_map T.measurable C₀.chart.symm.measurable,hComp,
    ←Measure.map_map C₁.chart.symm.measurable F.measurable,hF.map_eq]

universe u v w

/-- The original same-pants transposition gives the marked relabeling and
its measure equality after each actual cut sequence. -/
theorem original_measured_marked_boundary_transposition_same_pants
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (S : ClassicalBorderedSlices W)
    (g n : ℕ) (hs : WP.Stable g n)
    (l : SL2Lift (Deck (W.typeData g n hs).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants (W.typeData g n hs).reference (W.typeData g n hs).referencePeripheral g)
    (i j : Fin n) (hij : i ≠ j) (k : Fin (pantsDimension g n))
    (hSame : let C := W.typeData g n hs
      let F := orderedCut l.group (actualReferencePantsCut C.reference l C.referencePeripheral D).classes
      let β := peripheralCuspClassEquiv C.reference.val l C.referencePeripheral
      cuspVertex l.group F (β i) = cuspVertex l.group F (β j))
    (L : Fin n → ℝ) (hL : ∀ a, 0 ≤ L a)
    (C₀ : MeasurablePhysicalFNCoordinates D L)
    (C₁ : MeasurablePhysicalFNCoordinates D (L ∘ Equiv.swap i j))
    (h₀ : C₀.measure = BorderedWP.markedFNMeasure ((S.typeSource g n hs).family.coordinates L hL))
    (h₁ : C₁.measure = BorderedWP.markedFNMeasure
      ((S.typeSource g n hs).family.coordinates (L ∘ Equiv.swap i j) (fun a => hL (Equiv.swap i j a)))) :
    ∃ r : PeripheralRelabelling (W.typeData g n hs).referencePeripheral (Equiv.swap i j),
      MeasurePreserving (r.markedHomeomorph (W.typeData g n hs).referencePeripheral L)
        (BorderedWP.markedFNMeasure ((S.typeSource g n hs).family.coordinates L hL))
        (BorderedWP.markedFNMeasure ((S.typeSource g n hs).family.coordinates
          (L ∘ Equiv.swap i j) (fun a => hL (Equiv.swap i j a)))) := by
  let P := (W.typeData g n hs).referencePeripheral
  obtain ⟨r,hr⟩ := original_same_chamber_cusp_swap_fixes_reference_cuffs P l D i j hij k hSame
  have h := original_measurable_marked_measure_preserved_of_common_cuff_traces l C₀ C₁ r (Equiv.refl _) hr
  rw [h₀,h₁] at h
  exact ⟨r, h⟩

/-- The original same-pants transposition descends after any actual cut
sequence supplying the same WP measure on its final physical charts. -/
theorem original_measured_stable_boundary_transposition_same_pants
    {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u,v} Ψ}
    {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H}
    {hc : CompleteAmbient A} {B : SourceBundle A hc}
    (W : ClassicalWPSource B) (S : ClassicalBorderedSlices W)
    (g n : ℕ) (hs : WP.Stable g n)
    (l : SL2Lift (Deck (W.typeData g n hs).reference.val))
    [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (D : ReferencePants (W.typeData g n hs).reference (W.typeData g n hs).referencePeripheral g)
    (i j : Fin n) (hij : i ≠ j) (k : Fin (pantsDimension g n))
    (hSame : let C := W.typeData g n hs
      let F := orderedCut l.group (actualReferencePantsCut C.reference l C.referencePeripheral D).classes
      let β := peripheralCuspClassEquiv C.reference.val l C.referencePeripheral
      cuspVertex l.group F (β i) = cuspVertex l.group F (β j))
    (L : Fin n → ℝ) (hL : ∀ a, 0 ≤ L a)
    (C₀ : MeasurablePhysicalFNCoordinates D L)
    (C₁ : MeasurablePhysicalFNCoordinates D (L ∘ Equiv.swap i j))
    (h₀ : C₀.measure = BorderedWP.markedFNMeasure ((S.typeSource g n hs).family.coordinates L hL))
    (h₁ : C₁.measure = BorderedWP.markedFNMeasure
      ((S.typeSource g n hs).family.coordinates (L ∘ Equiv.swap i j) (fun a => hL (Equiv.swap i j a)))) :
    BoundaryRelabelBetween W S g n hs L (L ∘ Equiv.swap i j) hL (fun a => hL (Equiv.swap i j a)) := by
  obtain ⟨r, hr⟩ := original_measured_marked_boundary_transposition_same_pants
    W S g n hs l D i j hij k hSame L hL C₀ C₁ h₀ h₁
  exact stable_boundary_relabel_of_marked_transport W S g n hs L hL (Equiv.swap i j) r hr

#print axioms original_measurable_marked_measure_preserved_of_common_cuff_traces
#print axioms original_measured_stable_boundary_transposition_same_pants

end WP.V5.BoundaryRelabelProposal
