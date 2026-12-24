import Papers.WP.Proof.Local.GenuineCutModuli.ActualInputs
import Papers.WP.Proof.Local.GenuineCutModuli.Relabelling

/-! TYPE-only normal classical proposal on the TRUE actual cut. No theorem,
inhabitant, axiom, sorry, paper estimate or integration-result field is supplied. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators
namespace WP.V5.GenuineChildCut
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {g n : ℕ}
local instance targetLiftDiscrete (X : G.Moduli g n (fun _=>0)) :
    DiscreteTopology (CoherentLift.chosenSourceLift (A.model g n X).surface).group :=
  CoherentLift.source_lift_discrete (A.model g n X).surface _
local instance targetLiftFree (X : G.Moduli g n (fun _=>0)) :
    IsCancelSMul (CoherentLift.chosenSourceLift (A.model g n X).surface).group ℍ :=
  CoherentLift.source_lift_free (A.model g n X).surface _

section AtLift

variable (lift : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))
  (labels : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (lift X).group)
  {r : ℕ} (D : MulticurveCutData n r) (W : ℝ)

/-- The actual half-side bijection for the supplied lift. -/
def actualHalfSideAtLift (p : ActualPointAtLift A hcA lift labels D W)
    (c : Fin (actualDescriptorAtLift A hcA lift labels D W p).components)
    (j : Fin (actualPieceAtLift A hcA lift labels D W p c).model.boundaries) :
    {e : Fin r × Fin 2 // (actualDescriptorAtLift A hcA lift labels D W p).edgeVertex e=c} :=
  OriginalMarkedCut.halfSideEquiv (A.model g n p.1) (hcA g n p.1)
    (lift p.1)
    (nativeTuple (A.model g n p.1) (hcA g n p.1)
      (lift p.1) p.2.val)
    (nativeTuple_injective (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_simple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_disjoint (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (labels p.1) c j

def targetBoundaryIndexAtLift (p : ActualPointAtLift A hcA lift labels D W)
    (a : MulticurveCutData.Isomorphism (actualDescriptorAtLift A hcA lift labels D W p) D)
    (c : Fin (actualDescriptorAtLift A hcA lift labels D W p).components)
    (b : (actualDescriptorAtLift A hcA lift labels D W p).Boundary c) :
    Fin (D.boundaryCount (a.vertexEquiv c)) :=
  Fintype.equivFin _ (boundaryMap (actualDescriptorAtLift A hcA lift labels D W p) a c b)

variable {B : SourceBundle A hcA} (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The original marked geometric identification on that exact cut. -/
def ReindexedPieceIdentificationAtLift (p : ActualPointAtLift A hcA lift labels D W)
    (a : MulticurveCutData.Isomorphism (actualDescriptorAtLift A hcA lift labels D W p) D)
    (c : Fin (actualDescriptorAtLift A hcA lift labels D W p).components)
    (Y : G.Moduli (D.genus (a.vertexEquiv c)) (D.boundaryCount (a.vertexEquiv c))
      (D.boundaryLengths (actualLengthsAtLift A hcA lift labels D W p).val (a.vertexEquiv c))) : Prop :=
  ∃ rho : PieceRepresentation W0 D st (actualLengthsAtLift A hcA lift labels D W p).val (a.vertexEquiv c),
    ∃ C : CoreCoordinateRealization (actualPieceAtLift A hcA lift labels D W p c).model.surface
        (BorderedWP.markedImage rho),
      ((S.typeSource _ _ (st (a.vertexEquiv c))).toOriginal _
        (cutLengthFace D (actualLengthsAtLift A hcA lift labels D W p) (a.vertexEquiv c)).nonnegative
        (BorderedWP.toModuli rho)=Y) ∧
      (actualPieceAtLift A hcA lift labels D W p c).model.genus=D.genus (a.vertexEquiv c) ∧
      (∀ j : Fin (actualPieceAtLift A hcA lift labels D W p c).model.boundaries,
        D.boundaryLengths (actualLengthsAtLift A hcA lift labels D W p).val (a.vertexEquiv c)
          (targetBoundaryIndexAtLift A hcA lift labels D W p a c
            (Sum.inr (actualHalfSideAtLift A hcA lift labels D W p c j))) =
          (actualPieceAtLift A hcA lift labels D W p c).model.curves.length
            ((actualPieceAtLift A hcA lift labels D W p c).boundary.curve j) ∧
        SameBoundaryDeckClass (actualPieceAtLift A hcA lift labels D W p c).model.surface
          (((actualPieceAtLift A hcA lift labels D W p c).model.curves.representative
            ((actualPieceAtLift A hcA lift labels D W p c).boundary.curve j)).deck : DeckIsometry)
          (C.coordinate * rho.val.hom ((pieceReference W0 D st (a.vertexEquiv c)).generator
            (targetBoundaryIndexAtLift A hcA lift labels D W p a c
              (Sum.inr (actualHalfSideAtLift A hcA lift labels D W p c j)))) * C.coordinate⁻¹)) ∧
      (∀ j : {i : Fin n // (actualDescriptorAtLift A hcA lift labels D W p).cuspVertex i=c},
        SameBoundaryDeckClass (A.model g n p.1).surface
          (pslToIsometryHom (C.coordinate * rho.val.hom
            ((pieceReference W0 D st (a.vertexEquiv c)).generator
              (targetBoundaryIndexAtLift A hcA lift labels D W p a c (Sum.inl j))) * C.coordinate⁻¹))
          (((lift p.1).equivalence
            (cuspClassPrimitive
              (lift p.1).group
              (labels p.1 j.val)).val).val))

/-- Pointwise reindexing of the actual cut, including its peripheral labels. -/
def PointwiseReindexedFamilyAtLift
    (F : ∀p : ActualPointAtLift A hcA lift labels D W,
      PieceTuple (G := G) D (actualLengthsAtLift A hcA lift labels D W p).val) : Prop :=
  ∀p : ActualPointAtLift A hcA lift labels D W,
    ∃ a : MulticurveCutData.Isomorphism (actualDescriptorAtLift A hcA lift labels D W p) D,
      ∀c, ReindexedPieceIdentificationAtLift A hcA lift labels D W W0 S st p a c (F p (a.vertexEquiv c))

end AtLift

variable (β : ∀X : G.Moduli g n (fun _=>0),
    Fin n≃ParabolicCuspClass (CoherentLift.chosenSourceLift (A.model g n X).surface).group)
  {r : ℕ} (D : MulticurveCutData n r) (W : ℝ)

/-- Reuse the original TRUE cut factory's complete actual half-side bijection. -/
def actualHalfSide (p : ActualPoint A hcA β D W)
    (c : Fin (actualDescriptor A hcA β D W p).components)
    (j : Fin (actualPiece A hcA β D W p c).model.boundaries) :
    {e : Fin r × Fin 2 // (actualDescriptor A hcA β D W p).edgeVertex e=c} :=
  OriginalMarkedCut.halfSideEquiv (A.model g n p.1) (hcA g n p.1)
    (CoherentLift.chosenSourceLift (A.model g n p.1).surface)
    (nativeTuple (A.model g n p.1) (hcA g n p.1)
      (CoherentLift.chosenSourceLift (A.model g n p.1).surface) p.2.val)
    (nativeTuple_injective (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_simple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_disjoint (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (β p.1) c j

def targetBoundaryIndex (p : ActualPoint A hcA β D W)
    (a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D W p) D)
    (c : Fin (actualDescriptor A hcA β D W p).components)
    (b : (actualDescriptor A hcA β D W p).Boundary c) :
    Fin (D.boundaryCount (a.vertexEquiv c)) :=
  Fintype.equivFin _ (boundaryMap (actualDescriptor A hcA β D W p) a c b)

variable {B : SourceBundle A hcA} (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- Normal labelled reverse-Fricke specification after one WHOLE descriptor
isomorphism. It has no count, rate, integrability, law or paper support clause.
The full CoreCoordinateRealization is the EXISTING specification, not a new one. -/
def ReindexedPieceIdentification (p : ActualPoint A hcA β D W)
    (a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D W p) D)
    (c : Fin (actualDescriptor A hcA β D W p).components)
    (Y : G.Moduli (D.genus (a.vertexEquiv c)) (D.boundaryCount (a.vertexEquiv c))
      (D.boundaryLengths (actualLengths A hcA β D W p).val (a.vertexEquiv c))) : Prop :=
  ∃ rho : PieceRepresentation W0 D st (actualLengths A hcA β D W p).val (a.vertexEquiv c),
    ∃ C : CoreCoordinateRealization (actualPiece A hcA β D W p c).model.surface
        (BorderedWP.markedImage rho),
      ((S.typeSource _ _ (st (a.vertexEquiv c))).toOriginal _
        (cutLengthFace D (actualLengths A hcA β D W p) (a.vertexEquiv c)).nonnegative
        (BorderedWP.toModuli rho)=Y) ∧
      (actualPiece A hcA β D W p c).model.genus=D.genus (a.vertexEquiv c) ∧
      (∀ j : Fin (actualPiece A hcA β D W p c).model.boundaries,
        D.boundaryLengths (actualLengths A hcA β D W p).val (a.vertexEquiv c)
          (targetBoundaryIndex A hcA β D W p a c
            (Sum.inr (actualHalfSide A hcA β D W p c j))) =
          (actualPiece A hcA β D W p c).model.curves.length
            ((actualPiece A hcA β D W p c).boundary.curve j) ∧
        SameBoundaryDeckClass (actualPiece A hcA β D W p c).model.surface
          (((actualPiece A hcA β D W p c).model.curves.representative
            ((actualPiece A hcA β D W p c).boundary.curve j)).deck : DeckIsometry)
          (C.coordinate * rho.val.hom ((pieceReference W0 D st (a.vertexEquiv c)).generator
            (targetBoundaryIndex A hcA β D W p a c
              (Sum.inr (actualHalfSide A hcA β D W p c j)))) * C.coordinate⁻¹)) ∧
      (∀ j : {i : Fin n // (actualDescriptor A hcA β D W p).cuspVertex i=c},
        SameBoundaryDeckClass (A.model g n p.1).surface
          (pslToIsometryHom (C.coordinate * rho.val.hom
            ((pieceReference W0 D st (a.vertexEquiv c)).generator
              (targetBoundaryIndex A hcA β D W p a c (Sum.inl j))) * C.coordinate⁻¹))
          (((CoherentLift.chosenSourceLift (A.model g n p.1).surface).equivalence
            (cuspClassPrimitive
              (CoherentLift.chosenSourceLift (A.model g n p.1).surface).group
              (β p.1 j.val)).val).val))

/-- Pure pointwise geometry on the SAME actual tuples. Higher's OWN
finite-cut/marked-point constructions and the remaining D0 covariance belong
here, independently of every integration statement and observable. -/
def PointwiseReindexedFamily
    (F : ∀p : ActualPoint A hcA β D W,
      PieceTuple (G := G) D (actualLengths A hcA β D W p).val) : Prop :=
  ∀p : ActualPoint A hcA β D W,
    ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hcA β D W p) D,
      ∀c, ReindexedPieceIdentification A hcA β D W W0 S st p a c (F p (a.vertexEquiv c))

/-- Exact invariant, twist-integrated generic conclusion. The product WP
measures are UNNORMALIZED full-orbifold measures and the physical Jacobian
appears once. No extra handle half, second volume product or probability. -/
def DisintegrationConclusions
    (F : ∀p : ActualPoint A hcA β D W,
      PieceTuple (G := G) D (actualLengths A hcA β D W p).val) : Prop :=
  ∀ Ψ : CutModuli (W0 := W0) (D := D) S st → ℝ≥0∞,
    Measurable Ψ → InvariantObservable W0 S D st Ψ →
    Measurable (trueShapeSum A hcA β D W W0 S st F Ψ) ∧
    Measurable (fun x : PositiveLengths r =>
      ∫⁻Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) ∧
    (∫⁻X,trueShapeSum A hcA β D W W0 S st F Ψ X ∂G.wpMeasure g n (fun _=>0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
          (∫⁻Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) *
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure

/-- TYPE-only candidate for independent classical review: only the generic
law for a GIVEN normally identified family. It does not assert Higher's own
pointwise construction, D0 covariance, or any paper statistic. NO inhabitant. -/
def ClassicalGenuineChildDisintegrationTarget (hg : WP.Stable g n) : Prop :=
  SourceLabelsAgree A hcA β W0 hg → (g,n)≠(1,1) → (g,n)≠(2,0) →
  D.ConnectedWithin Finset.univ →
  (∑ c, D.genus c)+r+1=g+D.components →
  ∀F : ∀p : ActualPoint A hcA β D W,
      PieceTuple (G := G) D (actualLengths A hcA β D W p).val,
    PointwiseReindexedFamily A hcA β D W W0 S st F →
      DisintegrationConclusions A hcA β D W W0 S st F

/-- Full source-facing dictionary and law, WITHOUT an inhabitant. One family
and one whole descriptor isomorphism per tuple precede ALL Psi. Defining this
Prop supplies neither the OWN pointwise witness nor the generic classical law. -/
def GenuineChildCutIntegrationTarget (hg : WP.Stable g n) : Prop :=
  SourceLabelsAgree A hcA β W0 hg → (g,n)≠(1,1) → (g,n)≠(2,0) →
  D.ConnectedWithin Finset.univ →
  (∑ c, D.genus c)+r+1=g+D.components →
  ∃ F : ∀p : ActualPoint A hcA β D W,
      PieceTuple (G := G) D (actualLengths A hcA β D W p).val,
    PointwiseReindexedFamily A hcA β D W W0 S st F ∧
      DisintegrationConclusions A hcA β D W W0 S st F

end WP.V5.GenuineChildCut
