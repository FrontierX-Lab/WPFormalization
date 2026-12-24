import Papers.WP.Proof.Local.CarrierCut.Bounded
import Papers.WP.Proof.Local.SupportCreator.Bounded

/-! The actual primitive-window support event supplies the constructed
carrier, its own perimeter budget and its selected cut/physical box. There
is no incoming carrier-to-cut image equation, star or length-box condition. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false
universe u v w z
open Set
open scoped Classical BigOperators UpperHalfPlane
namespace WP.V5.CarrierCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicBoundaryGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint
open WP.V5.Local.BasedCarrier WP.V5.Local.WordClusters WP.V5.Local.ClusterBoundaries
open WP.V5.Local.FilledComponent WP.V5.Local.SupportConjugation WP.V5.Local.SupportEvent
open WP.V5.Local.CarrierPartition WP.V5.Local.FixedTuple WP.V5.Local.TupleAnnular
open WP.V5.Stage1.FinitePrimitive WP.V5.SupportCreator WP.Critical

def windowPerimeterBudget (R : ℝ) (j : ℕ) : ℝ :=
  4*R*(2*(j:ℝ)+(2*(j:ℝ))^2)

lemma supportingPiece_image_nonempty (B : BorderedGeometry.{u,v})
    (F : Finset B.curves.Primitive) (hF : F.Nonempty) (Q : SupportingPieceData B F) :
    (Q.piece.point '' intrinsicInterior Q.piece.model).Nonempty := by
  obtain ⟨γ,hγ⟩:=hF
  obtain ⟨p,hp⟩:=WP.Critical.ShortConfiguration.primitive_trace_nonempty B γ
  exact ⟨p,Q.contains γ hγ hp⟩

/-- The existing OWN bounded same-Y presentation is consumed to construct
an actual ordered cut and its unique selected component, with the full
physical edge box as a conclusion. This intermediate budget certificate has
a true producer, used in the actual-window and nonzero-fibre theorems. -/
theorem exists_record_of_bounded_image
    {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
    {H : HyperbolicCurveGeometry.{u,v,w} G}
    (A : AmbientRealization H) (T : MulticurveTopology.{u,v,w,z} G H)
    (AC : AmbientCurveCompatibility A T) {g n : ℕ}
    (X : G.Moduli g n (fun _=>0)) (h : DeckRegularity (A.model g n X).surface)
    (l : SL2Lift (sourceDeck (A.model g n X).surface)) (R0 : ℝ) (j : ℕ)
    (Y : Set (A.model g n X).surface.Point)
    (hbudget : BoundedSupportImage (A.model g n X) (AC.complete_domain g n X) h l R0 j Y) :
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
  obtain ⟨W,D,s,hY,hperim⟩:=hbudget
  let Q:=clusterSupport (A.model g n X) (AC.complete_domain g n X) h W D
    (originalSupportingPieces (A.model g n X) (AC.complete_domain g n X) l) s.val s.property
  have hne := supportingPiece_image_nonempty (A.model g n X) _
    (clusterCurves_nonempty (A.model g n X) (AC.complete_domain g n X) h W D s.val) Q
  obtain ⟨hcard,κ,o,ho,hlen,hbox,hslots,hedges,hC⟩:=
    exists_bounded_boundary_record A T AC X Q.piece Q.region Q.boundary hne
      (windowPerimeterBudget R0 j) hperim
  refine ⟨Q.piece,Q.region,Q.boundary,hY,hperim,hcard,κ,o,ho,hlen,hbox,hslots,hedges,?_⟩
  intro C CD
  obtain ⟨c,hc,hunique⟩:=hC C CD
  refine ⟨c,⟨hY.trans hc.1,hc.2⟩,?_⟩
  intro d hd
  exact hunique d ⟨hY.symm.trans hd.1,hd.2⟩

end WP.V5.CarrierCut
