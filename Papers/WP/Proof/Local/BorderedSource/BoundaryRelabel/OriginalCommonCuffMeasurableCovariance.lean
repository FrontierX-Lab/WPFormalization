import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.TransportedActualFNChart
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.MeasurablePhysicalCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualFineCuffTransitivity
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.OriginalPhysicalTwistCoordinateAction

/-! A marked chart already constructed for the old pants reads the
original unchanged cuffs of a new pants before constructing its chart. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option maxHeartbeats 650000

open Set Function Topology
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.Statements WP.V5.Local.BorderedSource
open WP.V5.Local.CoreMarking (physicalLength_inv)

variable {R : CofiniteSurfaceGroup} {n g : ℕ} {P : PeripheralSystem R.val n} {L : Fin n → ℝ}

private def identityOriginalPeripheralMarking : PeripheralRelabelling P (Equiv.refl (Fin n)) where
  deck := MulEquiv.refl _
  peripheral := fun _ => ⟨1,Or.inl (by simp)⟩
  lift := Homeomorph.refl _
  lift_isotopy := isotopicToIdentity_refl
  lift_equivariant := fun _ _ => rfl

private theorem identityOriginalPeripheralMarking_markedClass
    (x : BorderedWP.MarkedClass P L) :
    (identityOriginalPeripheralMarking (P := P)).markedHomeomorph P L x = x := by
  obtain ⟨rho,rfl⟩ := Quot.exists_rep x
  change BorderedWP.toMarkedClass
    ((identityOriginalPeripheralMarking (P := P)).move P L rho) = BorderedWP.toMarkedClass rho
  apply Quot.sound
  exact ⟨1,fun _ => by simp [PeripheralRelabelling.move,PeripheralRelabelling.precompose,
    identityOriginalPeripheralMarking]⟩

/-- Equality of the actual common traces supplies the old coordinate
length and exact twist covariance for the new original physical action. -/
theorem original_same_trace_measurable_chart_reads_physical_cuff
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {D E : ReferencePants R P g} (C : MeasurablePhysicalFNCoordinates D L)
    (i j : Fin (pantsDimension g n)) (hTrace : curveTrace (D.axis i) = curveTrace (E.axis j)) :
    (∀ rho : BorderedWP.MarkedRepresentation P L,
      (C.chart (BorderedWP.toMarkedClass rho)).val.1 i = physicalLength (rho.val.hom (E.axis j).deck)) ∧
    (∀ (rho tau : BorderedWP.MarkedRepresentation P L) t,
      BorderedWP.PhysicalTwistRelation E j rho tau t → C.chart (BorderedWP.toMarkedClass tau) =
        borderedFNTwistCoordinate i (C.chart (BorderedWP.toMarkedClass rho)) t) := by
  let r := identityOriginalPeripheralMarking (P := P)
  have h : (projection R.val ∘ r.lift) '' axisWall (D.axis i) = curveTrace (E.axis j) := hTrace
  obtain ⟨r',s,hs,hDeck,hWall,hCl⟩ := original_marked_comparison_rebase_at_cuff l
    (D.axis i) (E.axis j) (D.simple i) (E.simple j) r h
  have hClass (x : BorderedWP.MarkedClass P L) : r'.markedHomeomorph P L x = x := by
    rw [hCl L]
    exact identityOriginalPeripheralMarking_markedClass x
  constructor
  · intro rho
    have hPoint : BorderedWP.toMarkedClass (r'.move P L rho) = BorderedWP.toMarkedClass rho :=
      hClass (BorderedWP.toMarkedClass rho)
    rw [← hPoint,C.actualLength]
    change physicalLength (rho.val.hom (r'.deck (D.axis i).deck)) = _
    rcases hs with he | he
    · rw [hDeck,he,zpow_one]
    · rw [hDeck,he,zpow_neg_one,map_inv,physicalLength_inv]
  · intro rho tau t ht
    obtain ⟨eta,hEta,hTw⟩ := original_bordered_transport_actual_physical_twist r' j i hWall s hs hDeck rho tau t ht
    have hMove (z : BorderedWP.MarkedRepresentation P L) :
        BorderedWP.toMarkedClass (r'.move P L z) = BorderedWP.toMarkedClass z :=
      hClass (BorderedWP.toMarkedClass z)
    rw [hMove tau] at hEta
    have h := C.actualTwist (r'.move P L rho) eta i t hTw
    rwa [hEta,hMove rho] at h

/-- Existing physical twists of the same literal cuff rebase to the new
choice of lifted axis. The original representation itself is retained. -/
theorem original_same_trace_physical_twist_exists
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {D E : ReferencePants R P g} (C : MeasurablePhysicalFNCoordinates D L)
    (i j : Fin (pantsDimension g n)) (hTrace : curveTrace (D.axis i) = curveTrace (E.axis j))
    (rho : BorderedWP.MarkedRepresentation P L) (t : ℝ) :
    ∃ tau : BorderedWP.MarkedRepresentation P L, BorderedWP.PhysicalTwistRelation E j rho tau t := by
  let r := identityOriginalPeripheralMarking (P := P)
  have h : (projection R.val ∘ r.lift) '' axisWall (E.axis j) = curveTrace (D.axis i) := hTrace.symm
  obtain ⟨r',s,hs,hDeck,hWall,hCl⟩ := original_marked_comparison_rebase_at_cuff l
    (E.axis j) (D.axis i) (E.simple j) (D.simple i) r h
  have hClass : BorderedWP.toMarkedClass (r'.move P L rho) = BorderedWP.toMarkedClass rho := by
    change r'.markedHomeomorph P L (BorderedWP.toMarkedClass rho) = BorderedWP.toMarkedClass rho
    rw [hCl L]
    exact identityOriginalPeripheralMarking_markedClass (BorderedWP.toMarkedClass rho)
  obtain ⟨tau,hTau⟩ := C.physicalTwists rho i t
  obtain ⟨eta,_,hEta⟩ := original_bordered_transport_actual_physical_twist r' i j
    hWall s hs hDeck rho tau t hTau
  obtain ⟨c,hc⟩ := actual_mixed_marked_conjugate_of_class_eq (r'.move P L rho) rho hClass
  obtain ⟨tau',_,hTau'⟩ := original_bordered_postconjugated_representative eta c⁻¹
  exact ⟨tau',original_physicalTwistRelation_postconjugate E j (r'.move P L rho) eta rho tau'
    c⁻¹ t (fun d => by rw [inv_inv,hc]) hTau' hEta⟩

/-- Rebase a physical measurable chart along unchanged original traces.
Its underlying measurable equivalence is literally the given chart. -/
def original_measurable_physical_chart_of_same_traces
    (l : SL2Lift (Deck R.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    {D E : ReferencePants R P g} (C : MeasurablePhysicalFNCoordinates D L)
    (hTrace : ∀ i, curveTrace (D.axis i) = curveTrace (E.axis i)) :
    MeasurablePhysicalFNCoordinates E L where
  chart := C.chart
  physicalTwists rho i t := original_same_trace_physical_twist_exists l C i i (hTrace i) rho t
  actualLength rho i :=
    (original_same_trace_measurable_chart_reads_physical_cuff l C i i (hTrace i)).1 rho
  actualTwist rho tau i t h :=
    (original_same_trace_measurable_chart_reads_physical_cuff l C i i (hTrace i)).2 rho tau t h

#print axioms original_same_trace_measurable_chart_reads_physical_cuff

end WP.V5.BoundaryRelabelProposal
