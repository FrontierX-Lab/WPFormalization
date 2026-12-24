import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricTwoCrossingWords
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualGeometricOnceCrossingMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.RebasedNativeCuffReference
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.NativeSharedChangedCuffMeasure
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualMarkedWPPantsMoveChain

/-! Measure invariance for a specified physical four-ended A change between
two genuine reference decompositions, using their actual two crossings. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option Elab.async false

open Set Function MeasureTheory
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.BoundaryRelabelProposal

open WP WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.FN WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BorderedSource WP.V5.Local.Statements WP.V5.Local.WPSource
open WP.V5.Local.MarkedReference WP.V5.Stage1.CoherentLift WP.V5.Spectral.ActualCuspCountProof
open WP.V5.Task2.CriticalMoving.Joint (liftHomeomorph)
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut

section ReferenceOnly

variable {R₀ : CofiniteSurfaceGroup} {g n : ℕ} {P₀ : PeripheralSystem R₀.val n}
  {D E : ReferencePants R₀ P₀ g} {L : Fin n → ℝ}

set_option maxHeartbeats 1800000 in
-- The two finite-cut presentations are read through the same native deck lift.
/-- The genuine four-ended change becomes an exact physical A move after
rebasing the original lifts and keeping the two marked charts. -/
theorem exists_original_measurable_reference_two_crossing_cuff_move
    (l : SL2Lift (Deck R₀.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (e : Fin (pantsDimension g n))
    (hSpectator : ∀ j : {j // j ≠ e}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hNe : curveTrace (E.axis e) ≠ curveTrace (D.axis e))
    (p q : OrbitSurface R₀.val) (hPQ : p ≠ q)
    (hTwo : curveTrace (E.axis e) ∩ curveTrace (D.axis e) = {p,q})
    (hOld : let C := actualReferencePantsCut R₀ l P₀ D
      let T := cutData l.group C.classes C.injective C.simple C.disjoint
        (actual_reference_native_finite_area R₀ l) (peripheralCuspClassEquiv R₀.val l P₀)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1))
    (hNew : let C := actualReferencePantsCut R₀ l P₀ E
      let T := cutData l.group C.classes C.injective C.simple C.disjoint
        (actual_reference_native_finite_area R₀ l) (peripheralCuspClassEquiv R₀.val l P₀)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1)) :
    ∃ (D' E' : ReferencePants R₀ P₀ g)
      (hDt : ∀ j, curveTrace (D.axis j) = curveTrace (D'.axis j))
      (hEt : ∀ j, curveTrace (E.axis j) = curveTrace (E'.axis j)),
      let C₀' := original_measurable_physical_chart_of_same_traces l C₀ hDt
      let C₁' := original_measurable_physical_chart_of_same_traces l C₁ hEt
      OriginalMarkedPantsMeasureMove ⟨D', C₀'⟩ ⟨E', C₁'⟩ := by
  classical
  let Δ := l.group
  let Q := liftHomeomorph R₀.val l
  let β := peripheralCuspClassEquiv R₀.val l P₀
  let hf := actual_reference_native_finite_area R₀ l
  let C := actualReferencePantsCut R₀ l P₀ D
  let J := actualReferencePantsCut R₀ l P₀ E
  let κ := C.classes
  let κ' := J.classes
  let I := {j : Fin (pantsDimension g n) // j ≠ e}
  let ι : Fin (Fintype.card I) ↪ Fin (pantsDimension g n) :=
    (Fintype.equivFin I).symm.toEmbedding.trans (Function.Embedding.subtype _)
  have hOmit (j : Fin (pantsDimension g n)) : j ∉ range ι ↔ j = e := by
    constructor
    · intro hj
      by_contra h
      refine hj ⟨Fintype.equivFin I ⟨j,h⟩, ?_⟩
      change ((Fintype.equivFin I).symm (Fintype.equivFin I ⟨j,h⟩)).val = j
      rw [Equiv.symm_apply_apply]
    · rintro rfl ⟨i, hi⟩
      exact ((Fintype.equivFin I).symm i).property hi
  have hOldTrace (j : Fin (pantsDimension g n)) :
      Q '' Classes.trace Δ (κ j) = curveTrace (D.axis j) := by
    change Q '' Classes.trace Δ (C.classes j) = _
    rw [C.class_eq j, Classes.trace_classOf, image_image]
    rfl
  have hNewTrace (j : Fin (pantsDimension g n)) :
      Q '' Classes.trace Δ (κ' j) = curveTrace (E.axis j) := by
    change Q '' Classes.trace Δ (J.classes j) = _
    rw [J.class_eq j, Classes.trace_classOf, image_image]
    rfl
  have hKeep : κ' ∘ ι = κ ∘ ι := by
    funext i
    apply WP.V5.Stage1.FinitePrimitive.primitive_trace_injective Δ
    apply Q.injective.image_injective
    change Q '' Classes.trace Δ (κ' (ι i)) = Q '' Classes.trace Δ (κ (ι i))
    rw [hNewTrace, hOldTrace]
    exact (hSpectator ((Fintype.equivFin I).symm i)).symm
  have hChange : κ' e ≠ κ e := by
    intro h
    apply hNe
    rw [← hNewTrace, ← hOldTrace, h]
  have hTwo' : Classes.trace Δ (κ' e) ∩ Classes.trace Δ (κ e) = {Q.symm p,Q.symm q} := by
    apply Q.injective.image_injective
    rw [image_inter Q.injective, hOldTrace, hNewTrace, hTwo]
    simp
  obtain ⟨B⟩ := actual_geometric_two_crossing_shared_words Δ κ κ' C.injective J.injective
    C.simple J.simple C.disjoint J.disjoint hf β ι e hOmit hOld hNew hKeep hChange
    (Q.symm p) (Q.symm q) (Q.symm.injective.ne hPQ) hTwo'
  obtain ⟨D', _, hDa, _, _, hDt, _, _⟩ :=
    original_reference_pants_of_rebased_native_waists l D e κ (fun _ _ => rfl)
      C.simple C.disjoint (Homeomorph.refl _) 1 1
  obtain ⟨E', _, hEa, _, _, hEt, _, _⟩ :=
    original_reference_pants_of_rebased_native_waists l E e κ' (fun _ _ => rfl)
      J.simple J.disjoint (Homeomorph.refl _) B.γ 1
  have hWallA : axisLift Δ (κ e) 1 = axisWall (D'.axis e) := by
    rw [hDa]
    exact (nativeShiftedPhysicalWaist_range R₀ l (κ e) 1).symm
  have hWallB : axisLift Δ (κ' e) (1*B.γ) = axisWall (E'.axis e) := by
    rw [hEa, one_mul]
    exact (nativeShiftedPhysicalWaist_range R₀ l (κ' e) B.γ).symm
  let π := OrbitSurface.projection Δ
  have hTraceA : Classes.trace Δ (κ e) = π '' range (D'.axis e).axis :=
    (projection_axisLift Δ (κ e) 1).symm.trans (congrArg (fun V : Set ℍ => π '' V) hWallA)
  have hTraceB : Classes.trace Δ (κ' e) = π '' range (E'.axis e).axis :=
    (projection_axisLift Δ (κ' e) (1*B.γ)).symm.trans (congrArg (fun V : Set ℍ => π '' V) hWallB)
  let F := orderedCut Δ κ
  let F' := orderedCut Δ κ'
  obtain ⟨hAB,hBC,hABsides,hBCsides,hAy,hAz,hBx,hBy⟩ :=
    original_translated_native_shared_period_words l (D'.axis e) (E'.axis e)
      (D'.sides e) (E'.sides e)
      F F' (κ e) (κ' e) ((orderedCutEquiv Δ κ C.injective e).property)
      ((orderedCutEquiv Δ κ' J.injective e).property) hTraceA hTraceB
      (orderedCut_simple Δ κ C.simple) (orderedCut_simple Δ κ' J.simple)
      (orderedCut_disjoint Δ κ C.disjoint) (orderedCut_disjoint Δ κ' J.disjoint)
      B.X B.Y B.Z B.γ 1 hWallA hWallB B.oldPeriod B.newPeriod
      ⟨B.U,B.V,B.oldU,B.oldV,B.oldFrontierU,B.oldFrontierV,B.oldOpposite,B.oldY,B.oldZ⟩
      ⟨B.U',B.V',B.newU,B.newV,B.newFrontierU,B.newFrontierV,B.newOpposite,B.newX,B.newY⟩
      B.oldYReduced B.oldZReduced B.newXReduced B.newYReduced
  have hKeep' (j : {j // j ≠ e}) : curveTrace (D'.axis j.val) = curveTrace (E'.axis j.val) :=
    (hDt j.val).symm.trans ((hSpectator j).trans (hEt j.val))
  exact ⟨D', E', hDt, hEt, OriginalMarkedPantsMeasureMove.fourEnded e hKeep' _ _ _
    hAB hBC hABsides hBCsides hAy hAz hBx hBy⟩

/-- A genuine two-intersection four-ended cuff change preserves the full
original physical FN measure for the supplied actual charts. The nonloop
edge signatures are those of the original finite cut data. -/
theorem original_measurable_reference_two_crossing_cuff_measure
    (l : SL2Lift (Deck R₀.val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (e : Fin (pantsDimension g n))
    (hSpectator : ∀ j : {j // j ≠ e}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hNe : curveTrace (E.axis e) ≠ curveTrace (D.axis e))
    (p q : OrbitSurface R₀.val) (hPQ : p ≠ q)
    (hTwo : curveTrace (E.axis e) ∩ curveTrace (D.axis e) = {p,q})
    (hOld : let C := actualReferencePantsCut R₀ l P₀ D
      let T := cutData l.group C.classes C.injective C.simple C.disjoint
        (actual_reference_native_finite_area R₀ l) (peripheralCuspClassEquiv R₀.val l P₀)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1))
    (hNew : let C := actualReferencePantsCut R₀ l P₀ E
      let T := cutData l.group C.classes C.injective C.simple C.disjoint
        (actual_reference_native_finite_area R₀ l) (peripheralCuspClassEquiv R₀.val l P₀)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1)) :
    C₀.measure = C₁.measure := by
  obtain ⟨D', E', hDt, hEt, hMove⟩ :=
    exists_original_measurable_reference_two_crossing_cuff_move l C₀ C₁ e
      hSpectator hNe p q hPQ hTwo hOld hNew
  exact actual_marked_pants_path_preserves_measure l (Relation.ReflTransGen.single hMove)

end ReferenceOnly

universe u v w
variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} {A : AmbientRealization H}
  {hc : CompleteAmbient A} {SB : SourceBundle A hc}
  (W : ClassicalWPSource SB) {g n : ℕ} (st : Stable g n)

local notation "R" => (W.typeData g n st).reference
local notation "P" => (W.typeData g n st).referencePeripheral

variable {D E : ReferencePants (W.typeData g n st).reference
  (W.typeData g n st).referencePeripheral g} {L : Fin n → ℝ}

set_option maxHeartbeats 1800000 in
-- The two finite-cut presentations are read through the same native deck lift.
/-- The genuine four-ended change becomes an exact physical A move after
rebasing the original lifts and keeping the two marked charts. -/
theorem exists_original_measurable_geometric_two_crossing_cuff_move
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (e : Fin (pantsDimension g n))
    (hSpectator : ∀ j : {j // j ≠ e}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hNe : curveTrace (E.axis e) ≠ curveTrace (D.axis e))
    (p q : OrbitSurface (R).val) (hPQ : p ≠ q)
    (hTwo : curveTrace (E.axis e) ∩ curveTrace (D.axis e) = {p,q})
    (hOld : let C := actualReferencePantsCut R l P D
      let T := cutData l.group C.classes C.injective C.simple C.disjoint
        (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv (R).val l P)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1))
    (hNew : let C := actualReferencePantsCut R l P E
      let T := cutData l.group C.classes C.injective C.simple C.disjoint
        (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv (R).val l P)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1)) :
    ∃ (D' E' : ReferencePants R P g)
      (hDt : ∀ j, curveTrace (D.axis j) = curveTrace (D'.axis j))
      (hEt : ∀ j, curveTrace (E.axis j) = curveTrace (E'.axis j)),
      let C₀' := original_measurable_physical_chart_of_same_traces_native W st l C₀ hDt
      let C₁' := original_measurable_physical_chart_of_same_traces_native W st l C₁ hEt
      OriginalMarkedPantsMeasureMove ⟨D', C₀'⟩ ⟨E', C₁'⟩ := by
  exact exists_original_measurable_reference_two_crossing_cuff_move l C₀ C₁ e hSpectator hNe p q hPQ hTwo hOld hNew

/-- A genuine two-intersection four-ended cuff change preserves the full
original physical FN measure for the supplied actual charts. The nonloop
edge signatures are those of the original finite cut data. -/
theorem original_measurable_geometric_two_crossing_cuff_measure
    (l : SL2Lift (Deck (R).val)) [DiscreteTopology l.group] [IsCancelSMul l.group ℍ]
    (C₀ : MeasurablePhysicalFNCoordinates D L) (C₁ : MeasurablePhysicalFNCoordinates E L)
    (e : Fin (pantsDimension g n))
    (hSpectator : ∀ j : {j // j ≠ e}, curveTrace (D.axis j.val) = curveTrace (E.axis j.val))
    (hNe : curveTrace (E.axis e) ≠ curveTrace (D.axis e))
    (p q : OrbitSurface (R).val) (hPQ : p ≠ q)
    (hTwo : curveTrace (E.axis e) ∩ curveTrace (D.axis e) = {p,q})
    (hOld : let C := actualReferencePantsCut R l P D
      let T := cutData l.group C.classes C.injective C.simple C.disjoint
        (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv (R).val l P)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1))
    (hNew : let C := actualReferencePantsCut R l P E
      let T := cutData l.group C.classes C.injective C.simple C.disjoint
        (actual_reference_native_finite_area R l) (peripheralCuspClassEquiv (R).val l P)
      T.edgeVertex (e,0) ≠ T.edgeVertex (e,1)) :
    C₀.measure = C₁.measure := by
  exact original_measurable_reference_two_crossing_cuff_measure l C₀ C₁ e hSpectator hNe p q hPQ hTwo hOld hNew

end WP.V5.BoundaryRelabelProposal
