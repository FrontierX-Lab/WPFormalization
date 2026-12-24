import Papers.WP.Proof.Local.DisjointCarriers.CanonicalPrescribedFilledPair
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairShapeWP

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 3200000

universe u v w

namespace WP.V5.GenuineChildCut

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Local.WPSource
open WP.V5.Local.BorderedWP WP.V5.Local.BorderedSource
open WP.V5.Stage1 WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hcA : CompleteAmbient A) {g n : ℕ}
  (L : ∀ X : G.Moduli g n (fun _ => 0), SL2Lift (sourceDeck (A.model g n X).surface))

local instance (X : G.Moduli g n (fun _ => 0)) : DiscreteTopology (L X).group :=
  CoherentLift.source_lift_discrete (A.model g n X).surface (L X)

local instance (X : G.Moduli g n (fun _ => 0)) : IsCancelSMul (L X).group ℍ :=
  CoherentLift.source_lift_free (A.model g n X).surface (L X)

variable (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃ ParabolicCuspClass (L X).group)
  {r : ℕ} (D : MulticurveCutData n r) (W : ℝ)

variable {B : SourceBundle A hcA} (W0 : ClassicalWPSource B) (S : ClassicalBorderedSlices W0)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

/-- The derived moduli-valued parameter for a GIVEN full physical family.
It is not asserted measurable; invariant sums are the eventual conclusions. -/
def decodeWithLift
    (F : ∀p : PointWithLift A hcA L β D W,
      PieceTuple (G := G) D (lengthsWithLift A hcA L β D W p).val)
    (p : PointWithLift A hcA L β D W) : CutModuli (W0 := W0) (D := D) S st :=
  ⟨lengthsWithLift A hcA L β D W p, F p⟩

/-- Actual original tuples, not abstract T.orbitMem or a free catalogue.
No root selection, j/R test, recording multiplicity or paper cutoff enters. -/
def trueShapeSumWithLift
    (F : ∀p : PointWithLift A hcA L β D W,
      PieceTuple (G := G) D (lengthsWithLift A hcA L β D W p).val)
    (Ψ : CutModuli (W0 := W0) (D := D) S st → ℝ≥0∞)
    (X : G.Moduli g n (fun _=>0)) : ℝ≥0∞ := by
  classical
  exact ∑'σ : Window (A.model g n X) r W,
    if h : Nonempty (MulticurveCutData.Isomorphism
      (descriptor (A.model g n X) (hcA g n X) (L X) (β X) σ) D)
    then Ψ (decodeWithLift A hcA L β D W W0 S st F ⟨X,σ,h⟩) else 0

/-- Exact invariant, twist-integrated generic conclusion. The product WP
measures are UNNORMALIZED full-orbifold measures and the physical Jacobian
appears once. No extra handle half, second volume product or probability. -/
def disintegrationConclusionsWithLift
    (F : ∀p : PointWithLift A hcA L β D W,
      PieceTuple (G := G) D (lengthsWithLift A hcA L β D W p).val) : Prop :=
  ∀ Ψ : CutModuli (W0 := W0) (D := D) S st → ℝ≥0∞,
    Measurable Ψ → InvariantObservable W0 S D st Ψ →
    Measurable (trueShapeSumWithLift A hcA L β D W W0 S st F Ψ) ∧
    Measurable (fun x : PositiveLengths r =>
      ∫⁻Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) ∧
    (∫⁻X,trueShapeSumWithLift A hcA L β D W W0 S st F Ψ X ∂G.wpMeasure g n (fun _=>0)) =
      (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
        ∫⁻x : PositiveLengths r in {x | ∀e,x.val e≤W},
          (∫⁻Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) *
            ∏e,ENNReal.ofReal (x.val e) ∂positiveLengthMeasure


end WP.V5.GenuineChildCut

namespace WP.V5.RawFibre

open WP.External WP.External.HyperbolicPacking
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Stage1.CoherentLift WP.Geometry.HyperbolicCusps
open scoped MatrixGroups

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} {A : AmbientRealization H} {hc : CompleteAmbient A}
  {SB : SourceBundle A hc} (W₀ : ClassicalWPSource SB)

/-- The fixed original source marking determines the cusp labels on the
chosen lift. -/
def ambientSourceCuspEquiv (g n : ℕ) (st : WP.Stable g n)
    (X : G.Moduli g n (fun _ => 0)) :
    Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W₀ g n X).group :=
  Cusps.peripheralCuspEquiv (SB.group g n st X) (chosenAmbientWPLift W₀ g n X)
    ((W₀.typeData g n st).sourceCusps X).peripheral

end WP.V5.RawFibre

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Local.FN WP.V5.GenuineChildCut WP.V5.ReindexedCut WP.V5.ActualCutFibres WP.V5.CutSupport
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open scoped MatrixGroups UpperHalfPlane ENNReal Classical BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

variable (L₀ : ℝ)

local instance (X : G.Moduli g n (fun _ => 0)) :
    DiscreteTopology (chosenAmbientWPLift W g n X).group := source_lift_discrete (A.model g n X).surface (chosenAmbientWPLift W g n X)

local instance (X : G.Moduli g n (fun _ => 0)) :
    IsCancelSMul (chosenAmbientWPLift W g n X).group ℍ := source_lift_free (A.model g n X).surface (chosenAmbientWPLift W g n X)

/-- The original ambient sum over genuine ordered windows and incident
physical roots, with all terms read from the ambient union carrier. -/
def ambientPairStarShapeSum
    (β : ∀ X : G.Moduli g n (fun _ => 0),
      Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W g n X).group)
    (J : ∀ X : G.Moduli g n (fun _ => 0),
      IntersectingPair (A.model g n X) → Set (A.model g n X).surface.Point)
    (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ≥0∞)
    (X : G.Moduli g n (fun _ => 0)) : ℝ≥0∞ :=
  ∑' σ : Window (A.model g n X) r L₀,
    if h : Nonempty (MulticurveCutData.Isomorphism
      (descriptor (A.model g n X) (hc g n X) (chosenAmbientWPLift W g n X) (β X) σ) D)
    then
      let p : PointWithLift A hc (chosenAmbientWPLift W g n) β D L₀ := ⟨X,σ,h⟩
      ∑ c : Fin (descriptorWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p).components,
        if pairStarRoot (descriptorWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p) c then
          φ (unionPairFibre (A.model g n X) (J X)
            ((pieceWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p c).point '' intrinsicInterior (pieceWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p c).model)
            f q T) else 0
    else 0

/-- Both sign parts of the same original ordered union-pair sum have the
literal twist-integrated original WP law. The geometric carrier, cusp
labels, actual marked child family and sign parts are all matched in Lean. -/
theorem actual_original_cut_pair_shape_wp_canonical
    (hg : WP.Stable g n)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    let β := WP.V5.RawFibre.ambientSourceCuspEquiv W g n hg
    ∃ J : ∀ X : G.Moduli g n (fun _ => 0),
        IntersectingPair (A.model g n X) → Set (A.model g n X).surface.Point,
      (∀ X p, ∃ P : SupportingPieceData (A.model g n X) {p.val.1.val,p.val.2.val},
        P.piece.point '' intrinsicInterior P.piece.model = J X p ∧
        P.piece.model.surface.area univ ≤ ENNReal.ofReal
          (2 * ((A.model g n X).curves.length p.val.1.val + (A.model g n X).curves.length p.val.2.val)) ∧
        boundaryLength P.piece.boundary ≤
          2 * ((A.model g n X).curves.length p.val.1.val + (A.model g n X).curves.length p.val.2.val)) ∧
      (∀ T : ℝ, 0 ≤ T → ∃ C : ℝ, 0 < C ∧
        ∀ (X : G.Moduli g n (fun _ => 0)) (Y : Set (A.model g n X).surface.Point)
          (f q : ℝ → ℝ) (b₀ b₁ : ℝ), 0 ≤ b₀ → 0 ≤ b₁ →
          (∀ x, |f x| ≤ b₀) → (∀ x, |q x| ≤ b₁) →
          |unionPairFibre (A.model g n X) (J X) Y f q T| ≤ C*b₀*b₁) ∧
      ∀ (f q : ℝ → ℝ) (T : ℝ) (φ : ℝ → ℝ≥0∞),
        Measurable f → Measurable q → Measurable φ →
        let Ψ := cutPairShapeObservable A hc W S D st f q T φ
        let V := ambientPairStarShapeSum A hc W D L₀ β J f q T φ
        Measurable V ∧
        Measurable (fun x : PositiveLengths r =>
          ∫⁻ Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) ∧
        (∫⁻ X, V X ∂G.wpMeasure g n (fun _ => 0)) =
          (D.orientationStabilizerIndex : ℝ≥0∞)⁻¹ *
            ∫⁻ x : PositiveLengths r in {x | ∀ e, x.val e ≤ L₀},
              (∫⁻ Y : PieceTuple (G := G) D x.val, Ψ ⟨x,Y⟩ ∂pieceWP (G := G) D x.val) *
                ∏ e, ENNReal.ofReal (x.val e) ∂positiveLengthMeasure :=
  actual_original_cut_pair_shape_wp A hc W S D st L₀ hg h11 h20 hConn hEuler

variable (β : ∀ X : G.Moduli g n (fun _ => 0),
  Fin n ≃ ParabolicCuspClass (chosenAmbientWPLift W g n X).group)

/-- One actual supporting family and one real WP child decoder work for
every signed pair test. Each child retains its own original WP integral. -/
theorem actual_original_cut_pair_wp_fibre_readout_canonical
    (hg : WP.Stable g n) (hβ : sourceLabelsAgreeWithLift A hc (chosenAmbientWPLift W g n) β W hg)
    (h11 : (g,n) ≠ (1,1)) (h20 : (g,n) ≠ (2,0))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    ∃ (J : ∀ X : G.Moduli g n (fun _ => 0),
        IntersectingPair (A.model g n X) → Set (A.model g n X).surface.Point)
      (F : ∀ p : PointWithLift A hc (chosenAmbientWPLift W g n) β D L₀, PieceTuple (G := G) D (lengthsWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p).val),
      (∀ X p, ∃ P : SupportingPieceData (A.model g n X) {p.val.1.val,p.val.2.val},
        P.piece.point '' intrinsicInterior P.piece.model = J X p ∧
        P.piece.model.surface.area univ ≤ ENNReal.ofReal
          (2 * ((A.model g n X).curves.length p.val.1.val + (A.model g n X).curves.length p.val.2.val)) ∧
        boundaryLength P.piece.boundary ≤
          2 * ((A.model g n X).curves.length p.val.1.val + (A.model g n X).curves.length p.val.2.val)) ∧
      disintegrationConclusionsWithLift A hc (chosenAmbientWPLift W g n) β D L₀ W S st F ∧
      (∀ p : PointWithLift A hc (chosenAmbientWPLift W g n) β D L₀,
        ∃ a : MulticurveCutData.Isomorphism (descriptorWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p) D,
          ∀ (c : Fin (descriptorWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p).components) (f q : ℝ → ℝ) (T : ℝ),
            cutPairSignedTest A hc W S D st f q T (a.vertexEquiv c) (decodeWithLift A hc (chosenAmbientWPLift W g n) β D L₀ W S st F p) =
              unionPairFibre (A.model g n p.1) (J p.1)
                ((pieceWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p c).point '' intrinsicInterior (pieceWithLift A hc (chosenAmbientWPLift W g n) β D L₀ p c).model)
                f q T) ∧
      ∀ (f q : ℝ → ℝ) (T : ℝ), Measurable f → Measurable q → ∀ (c : Fin D.components) (x : PositiveLengths r),
        let L := cutLengthFace D x c
        let K := S.joint (D.genus c) (D.boundaryCount c) (st c) (zeroSlots D c)
        (∫ Y : G.Moduli (D.genus c) (D.boundaryCount c) L.val,
          fullCorePairTotalSignedScalar (pieceReference W D st c) (zeroSlots D c) f q T
            (moduliSlice (pieceReference W D st c) L
              (((S.typeSource _ _ (st c)).toOriginal L.val L.nonnegative).symm Y))
          ∂G.wpMeasure (D.genus c) (D.boundaryCount c) L.val) =
            ∫ Y, fullCorePairTotalSignedScalar (pieceReference W D st c) (zeroSlots D c) f q T Y ∂K.kernel L :=
  actual_original_cut_pair_wp_fibre_readout A hc W S D st L₀ β hg hβ h11 h20 hConn hEuler

end WP.V5.NSSecond
