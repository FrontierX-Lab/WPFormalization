import Papers.WP.Proof.Local.CarrierCut.Window
import Papers.WP.Proof.Local.SupportCreator.Cutoff
import Papers.WP.Proof.Local.TupleIntegral.WindowTests

/-! The actual source contribution produces its actual geometric cut box.
No perimeter, image-matching, star, box or WP-integrability result is a premise.
The old arbitrary connected-skeleton statement is untouched. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set MeasureTheory
open scoped Classical BigOperators UpperHalfPlane
namespace WP.V5.CarrierCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FilledComponent WP.V5.Local.SupportConjugation WP.V5.Local.SupportEvent
open WP.V5.Local.CarrierPartition WP.V5.Local.FixedTuple WP.V5.Local.TupleAnnular
open WP.V5.Local.TupleIntegral WP.V5.Stage1.PositiveTupleSplit WP.V5.SupportCreator WP.Critical
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G}

/-- Every actual primitive-window physical support is covered by a true
ordered cut whose entire edge vector lies in one uniform source box. -/
theorem actual_window_carrier_cut
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (h : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (SP : SupportingPieceClassics (A.model g n X) (AC.complete_domain g n X))
    (R0 : ℝ) (hR : 0≤R0) (j : ℕ)
    (a : PrimitiveDeckTuple (sourceGroup (A.model g n X).surface h) j) (x : PSL2)
    (hx : x∈windowFrames (sourceGroup (A.model g n X).surface h) R0 j a)
    (Y : Set (A.model g n X).surface.Point)
    (hY : physicalWordSupport (A.model g n X) (AC.complete_domain g n X) h SP Y
      (fun i=>(a.val i:PSL2))) :
    ∃ Q : IntrinsicPiece (A.model g n X),
      ∃ _QD : IntrinsicRegionData (A.model g n X) Q,
      ∃ _BD : IntrinsicBoundaryData (A.model g n X) Q,
      Y=Q.point '' intrinsicInterior Q.model ∧
      boundaryLength Q.boundary≤windowPerimeterBudget R0 j ∧
      (boundaryCatalogue (A.model g n X) Q).card≤Q.model.boundaries ∧
      ∃ κ : Fin (boundaryCatalogue (A.model g n X) Q).card→H.Primitive g n X,
        ∃ o : T.Orbit g n (boundaryCatalogue (A.model g n X) Q).card,
          ∃ ho : T.orbitMem o X κ,
          (∑e,H.length (κ e))≤windowPerimeterBudget R0 j ∧
          (fun e=>H.length (κ e))∈cutLengthBox _ (windowPerimeterBudget R0 j) ∧
          (∀ i : Fin Q.model.boundaries,∃!e,
            A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
          (∀ e,∃ i : Fin Q.model.boundaries,
            A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
          ∀ C : CutComponentRealization A T o X κ ho,
            ∀ _CD : ∀c,IntrinsicRegionData (A.model g n X) (C.piece c),
            ∃!c : Fin (T.cut o).components,
              Y=(C.piece c).point '' intrinsicInterior (C.piece c).model ∧
              (C.piece c).model.negativeEuler=Q.model.negativeEuler ∧
              (∀ e,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c) := by
  exact exists_record_of_bounded_image A T AC X h l R0 j Y
    (supported_window_bounded_any_creator (A.model g n X) (AC.complete_domain g n X)
      h l SP R0 hR j a x hx Y hY)

/-- A nonzero ORIGINAL signed carrier fibre on the original primitive
window produces a bounded SAME-Y physical presentation, its true ordered cut,
unique actual component, and all-edge-star. The complete native quotient may
have infinite coarea. No default-zero integrability argument is used: the
existing zero-outside-budget theorem proves absolute integrability there. -/
theorem nonzero_source_carrier_cut
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (h : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface))
    (SP : SupportingPieceClassics (A.model g n X) (AC.complete_domain g n X))
    (W : Finset PSL2) (D : WordRootFamily (sourceGroup (A.model g n X).surface h) W)
    (s : SupportCluster (A.model g n X) (AC.complete_domain g n X) h W D)
    (R0 : ℝ) (hR : 0≤R0) (j : ℕ) (_hj : 1≤j)
    (f : WindowTuple R0 j→ℝ) (hf : Measurable f)
    (hne : carrierFrameIntegral (A.model g n X) (AC.complete_domain g n X) h SP W D s
      R0 j (extendWindowTest f)≠0) :
    let Y:=filledInterior (A.model g n X) (AC.complete_domain g n X) h W D SP s

    ∃ Q : IntrinsicPiece (A.model g n X),
      ∃ _QD : IntrinsicRegionData (A.model g n X) Q,
      ∃ _BD : IntrinsicBoundaryData (A.model g n X) Q,
      Y=Q.point '' intrinsicInterior Q.model ∧
      boundaryLength Q.boundary≤windowPerimeterBudget R0 j ∧
      (boundaryCatalogue (A.model g n X) Q).card≤Q.model.boundaries ∧
      ∃ κ : Fin (boundaryCatalogue (A.model g n X) Q).card→H.Primitive g n X,
        ∃ o : T.Orbit g n (boundaryCatalogue (A.model g n X) Q).card,
          ∃ ho : T.orbitMem o X κ,
          (∑e,H.length (κ e))≤windowPerimeterBudget R0 j ∧
          (fun e=>H.length (κ e))∈cutLengthBox _ (windowPerimeterBudget R0 j) ∧
          (∀ i : Fin Q.model.boundaries,∃!e,
            A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
          (∀ e,∃ i : Fin Q.model.boundaries,
            A.primitiveEquiv g n X (κ e)=Q.primitiveProjection (Q.boundary.curve i)) ∧
          ∀ C : CutComponentRealization A T o X κ ho,
            ∀ _CD : ∀c,IntrinsicRegionData (A.model g n X) (C.piece c),
            ∃!c : Fin (T.cut o).components,
              Y=(C.piece c).point '' intrinsicInterior (C.piece c).model ∧
              (C.piece c).model.negativeEuler=Q.model.negativeEuler ∧
              (∀ e,∃b:Fin 2,(T.cut o).edgeVertex (e,b)=c) := by
  dsimp only
  apply exists_record_of_bounded_image A T AC X h l R0 j _
  by_contra hbad
  exact hne (carrier_signed_zero_outside_budget (A.model g n X) (AC.complete_domain g n X)
    h l SP W D s R0 hR j hbad (extendWindowTest f) (measurable_extendWindowTest f hf)).2

end WP.V5.CarrierCut
