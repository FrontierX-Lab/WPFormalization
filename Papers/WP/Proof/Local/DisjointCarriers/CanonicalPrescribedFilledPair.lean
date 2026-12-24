import Papers.WP.Proof.Geometry.CoherentSL.SourceWithLift
import Papers.WP.Proof.Local.DisjointCarriers.PrescribedFilledPair
import Papers.WP.Proof.Local.DisjointCarriers.CanonicalCarrierInterior

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 1800000

universe u v w
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical ENNReal

namespace WP.V5.GenuineChildCut

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {g n : ℕ}
  (L : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))

local instance (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  CoherentLift.source_lift_discrete (A.model g n X).surface (L X)

local instance (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  CoherentLift.source_lift_free (A.model g n X).surface (L X)

variable (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L X).group)
  {r : ℕ} (D : MulticurveCutData n r) (W : ℝ)

/-- Each actual tuple is counted ONCE. An isomorphism exists, but its finite
multiplicity is not added to the tuple sum. No measurable-space instance here. -/
def PointWithLift := Σ X : G.Moduli g n (fun _=>0),
  {σ : Window (A.model g n X) r W // Nonempty (MulticurveCutData.Isomorphism
    (descriptor (A.model g n X) (hcA g n X) (L X) (β X) σ) D)}

def descriptorWithLift (p : PointWithLift A hcA L β D W) : MulticurveCutData n r :=
  descriptor (A.model g n p.1) (hcA g n p.1) (L p.1) (β p.1) p.2.val

def pieceWithLift (p : PointWithLift A hcA L β D W)
    (c : Fin (descriptorWithLift A hcA L β D W p).components) : IntrinsicPiece (A.model g n p.1) :=
  piece (A.model g n p.1) (hcA g n p.1) (L p.1) (β p.1) p.2.val c

def lengthsWithLift (p : PointWithLift A hcA L β D W) : PositiveLengths r :=
  ⟨fun i => (A.model g n p.1).curves.length (p.2.val.val i),
    fun _i => ((A.model g n p.1).curves.representative _).period_pos⟩

/-- Reuse the original TRUE cut factory's complete actual half-side bijection. -/
def halfSideWithLift (p : PointWithLift A hcA L β D W)
    (c : Fin (descriptorWithLift A hcA L β D W p).components)
    (j : Fin (pieceWithLift A hcA L β D W p c).model.boundaries) :
    {e : Fin r × Fin 2 // (descriptorWithLift A hcA L β D W p).edgeVertex e=c} :=
  OriginalMarkedCut.halfSideEquiv (A.model g n p.1) (hcA g n p.1)
    (L p.1)
    (nativeTuple (A.model g n p.1) (hcA g n p.1)
      (L p.1) p.2.val)
    (nativeTuple_injective (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_simple (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (nativeTuple_disjoint (A.model g n p.1) (hcA g n p.1) _ p.2.val)
    (β p.1) c j

def targetBoundaryIndexWithLift (p : PointWithLift A hcA L β D W)
    (a : MulticurveCutData.Isomorphism (descriptorWithLift A hcA L β D W p) D)
    (c : Fin (descriptorWithLift A hcA L β D W p).components)
    (b : (descriptorWithLift A hcA L β D W p).Boundary c) :
    Fin (D.boundaryCount (a.vertexEquiv c)) :=
  Fintype.equivFin _ (boundaryMap (descriptorWithLift A hcA L β D W p) a c b)

variable {B : SourceBundle A hcA} (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- Normal labelled reverse-Fricke specification after one WHOLE descriptor
isomorphism. It has no count, rate, integrability, law or paper support clause.
The full CoreCoordinateRealization is the EXISTING specification, not a new one. -/
def reindexedIdentificationWithLift (p : PointWithLift A hcA L β D W)
    (a : MulticurveCutData.Isomorphism (descriptorWithLift A hcA L β D W p) D)
    (c : Fin (descriptorWithLift A hcA L β D W p).components)
    (Y : G.Moduli (D.genus (a.vertexEquiv c)) (D.boundaryCount (a.vertexEquiv c))
      (D.boundaryLengths (lengthsWithLift A hcA L β D W p).val (a.vertexEquiv c))) : Prop :=
  ∃ rho : PieceRepresentation W0 D st (lengthsWithLift A hcA L β D W p).val (a.vertexEquiv c),
    ∃ C : CoreCoordinateRealization (pieceWithLift A hcA L β D W p c).model.surface
        (BorderedWP.markedImage rho),
      ((S.typeSource _ _ (st (a.vertexEquiv c))).toOriginal _
        (cutLengthFace D (lengthsWithLift A hcA L β D W p) (a.vertexEquiv c)).nonnegative
        (BorderedWP.toModuli rho)=Y) ∧
      (pieceWithLift A hcA L β D W p c).model.genus=D.genus (a.vertexEquiv c) ∧
      (∀ j : Fin (pieceWithLift A hcA L β D W p c).model.boundaries,
        D.boundaryLengths (lengthsWithLift A hcA L β D W p).val (a.vertexEquiv c)
          (targetBoundaryIndexWithLift A hcA L β D W p a c
            (Sum.inr (halfSideWithLift A hcA L β D W p c j))) =
          (pieceWithLift A hcA L β D W p c).model.curves.length
            ((pieceWithLift A hcA L β D W p c).boundary.curve j) ∧
        SameBoundaryDeckClass (pieceWithLift A hcA L β D W p c).model.surface
          (((pieceWithLift A hcA L β D W p c).model.curves.representative
            ((pieceWithLift A hcA L β D W p c).boundary.curve j)).deck : DeckIsometry)
          (C.coordinate * rho.val.hom ((pieceReference W0 D st (a.vertexEquiv c)).generator
            (targetBoundaryIndexWithLift A hcA L β D W p a c
              (Sum.inr (halfSideWithLift A hcA L β D W p c j)))) * C.coordinate⁻¹)) ∧
      (∀ j : {i : Fin n // (descriptorWithLift A hcA L β D W p).cuspVertex i=c},
        SameBoundaryDeckClass (A.model g n p.1).surface
          (pslToIsometryHom (C.coordinate * rho.val.hom
            ((pieceReference W0 D st (a.vertexEquiv c)).generator
              (targetBoundaryIndexWithLift A hcA L β D W p a c (Sum.inl j))) * C.coordinate⁻¹))
          (((L p.1).equivalence
            (cuspClassPrimitive
              (L p.1).group
              (β p.1 j.val)).val).val))

end WP.V5.GenuineChildCut

namespace WP.V5.Stage1.TrueCutRecording

open WP.External WP.External.HyperbolicPacking WP.V5.Local WP.V5.Local.Joint
open WP.V5.Local.Representation WP.V5.Local.WPSource WP.Geometry.HyperbolicCusps

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {g n : ℕ}
  (L : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))

local instance (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  CoherentLift.source_lift_discrete (A.model g n X).surface (L X)

local instance (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  CoherentLift.source_lift_free (A.model g n X).surface (L X)

/-- Fixed original Source9 labels, tested INSIDE the actual ambient PSL deck
group up to conjugacy/inversion. Arbitrary X-dependent cusp permutations do
not satisfy this condition merely because their cardinality is n. -/
def sourceLabelsAgreeWithLift
    (β : ∀X : G.Moduli g n (fun _=>0),Fin n≃ParabolicCuspClass (L X).group)
    {S : SourceBundle A hcA} (W0 : ClassicalWPSource S)
    (hg : WP.Stable g n) : Prop :=
  ∀X j,∃q : sourceDeck (A.model g n X).surface,
    let a : PSL2:=((L X).equivalence (cuspClassPrimitive (L X).group (β X j)).val).val
    let b : PSL2:=((W0.typeData g n hg).sourceCusps X).peripheral.generator j
    a=q.val*b*q.val⁻¹ ∨ a=q.val*b⁻¹*q.val⁻¹

end WP.V5.Stage1.TrueCutRecording

namespace WP.V5.Stage1.DisjointCarriers

open WP WP.External WP.External.HyperbolicPacking WP.External.PantsCluster
open WP.External.ShortFillingGeometry WP.External.ShortFullFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.FN
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource WP.V5.GenuineChildCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording WP.V5.ReindexedCut
open WP.V5.Stage1.PrimitiveCarrier WP.V5.Spectral.NativeCoreConjugacyProof
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.FinitePrimitive WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.V5.UnmarkedOrbital WP.V5.NSSecond WP.Geometry.HyperbolicCusps

variable {Ψ : PsiTheory} {G : WeilPeterssonGeometry.{u, v} Ψ}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H) (hc : CompleteAmbient A)
  {S : SourceBundle A hc} (W₀ : ClassicalWPSource S) (Slices : ClassicalBorderedSlices W₀)
  {g n r : ℕ} (D : MulticurveCutData n r) (st : ∀ i, Stable (D.genus i) (D.boundaryCount i))

variable (β : ∀ X : G.Moduli g n (fun _ => 0),
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group)
  (W : ℝ)

/-- Regluing the prescribed original children recovers the hull interiors and
their ambient boundary catalogues with the original repetition weights. -/
theorem actual_prescribed_filled_pair_regluing_canonical
    (hg : Stable g n) (hLabels : sourceLabelsAgreeWithLift A hc (chosenAmbientWPLift W₀ g n) β W₀ hg)
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ i, D.genus i) + r + 1 = g + D.components)
    (x : PositiveLengths r) (hW : ∀ e, x.val e ≤ W) (_τ : Fin r → ℝ)
    (ρ : ∀ i, PieceRepresentation W₀ D st x.val i)
    (roots : Fin 2 ↪ Fin D.components)
    (B : Fin 2 → BorderedGeometry.{u, w}) (R : ∀ j, BoundaryRealization (B j))
    (C : ∀ j, CoreCoordinateRealization (B j).surface (BorderedWP.markedImage (ρ (roots j))))
    (α : ∀ j, (B j).curves.Primitive) (hFill : ∀ j, FullFilling (B j) (R j) (α j)) :
    let Y : PieceTuple (G := G) D x.val := fun i =>
      (Slices.typeSource _ _ (st i)).toOriginal _ (cutLengthFace D x i).nonnegative
        (BorderedWP.toModuli (ρ i))
    ∃ (p : PointWithLift A hc (chosenAmbientWPLift W₀ g n) β D W) (a : (descriptorWithLift A hc (chosenAmbientWPLift W₀ g n) β D W p).Isomorphism D)
      (hx : lengthsWithLift A hc (chosenAmbientWPLift W₀ g n) β D W p = x),
      (∀ c, reindexedIdentificationWithLift A hc (chosenAmbientWPLift W₀ g n) β D W W₀ Slices st p a c
        ((hx.symm ▸ Y) (a.vertexEquiv c))) ∧
      let c (j : Fin 2) := a.vertexEquiv.symm (roots j)
      let Q (j : Fin 2) := pieceWithLift A hc (chosenAmbientWPLift W₀ g n) β D W p (c j)
      ∃ I : ∀ j, PantsIsometry (B j) (Q j).model,
        (∀ j, MeasurePreserving (I j).point (B j).surface.area (Q j).model.surface.area) ∧
        (∀ j γ, FullFilling (B j) (R j) γ ↔
          FullFilling (Q j).model (Q j).boundary ((I j).primitive γ)) ∧
        (∀ j f T, primitiveWeight (Q j).model f T ((I j).primitive (α j)) =
          primitiveWeight (B j) f T (α j)) ∧
        let S := A.model g n p.1
        let hc' := hc g n p.1
        let l := chosenAmbientWPLift W₀ g n p.1
        let κ := nativeTuple S hc' l p.2.val
        let hi := nativeTuple_injective S hc' l p.2.val
        let hs := nativeTuple_simple S hc' l p.2.val
        let hd := nativeTuple_disjoint S hc' l p.2.val
        let E := actualCutRegluingIsometry S hc' l (β p.1) κ hi hs hd
        let γ (j : Fin 2) := (Q j).primitiveProjection ((I j).primitive (α j))
        (∀ j f T, primitiveWeight S f T (γ j) = primitiveWeight (B j) f T (α j)) ∧
        ∃ _hγ : ∀ j, ¬ SimpleTrace S (γ j),
          (∀ j, E '' (actualRegluedPiecePoint S hc' l (β p.1) κ hi hs hd (c j) ''
            intrinsicInterior (Q j).model) = canonicalCarrierInterior S (γ j)) ∧
          Disjoint (S.curves.trace (γ 0)) (S.curves.trace (γ 1)) ∧
          let U := canonicalCarrierBoundaryCatalogue S (γ 0)
          let V := canonicalCarrierBoundaryCatalogue S (γ 1)
          (U ∪ V = Finset.univ.image (sourceCurve S hc' l κ) ↔
            ∀ e, ∃ b : Fin 2, D.edgeVertex (e,b) = roots 0 ∨ D.edgeVertex (e,b) = roots 1) := by
  obtain ⟨p, a, hx, hID, I, hMeasure, hIsFilling, hChildWeight, hAmbientWeight,
      hγ, hInterior, hDisjoint, hUnion⟩ :=
    actual_prescribed_filled_pair_regluing A hc W₀ Slices D st β W hg hLabels
      hConn hEuler x hW _τ ρ roots B R C α hFill
  refine ⟨p, a, hx, hID, I, hMeasure, hIsFilling, hChildWeight, hAmbientWeight,
    hγ, ?_, hDisjoint, ?_⟩
  · simpa only [← canonicalCarrierInterior_eq_actual] using! hInterior
  · simpa only [← canonicalCarrierBoundaryCatalogue_eq_normalized] using! hUnion

end WP.V5.Stage1.DisjointCarriers
