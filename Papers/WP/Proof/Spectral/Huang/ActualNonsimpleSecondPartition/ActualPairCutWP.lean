import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleSecondPartition.ActualPairCutKernel
import Papers.WP.Proof.Local.GenuineCutFamily.ClassicalConsumer
import Papers.WP.Proof.Local.ActualCutComponentFamily.Components

/-! The original measured pair statistic on the genuine disintegration
of the same paper cut, including its actual marked child WP measure. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v w

namespace WP.V5.NSSecond

open Set MeasureTheory
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry WP.External.ShortIntrinsicRegionGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Local.BorderedSource WP.V5.Local.FN WP.V5.Local.CutSlot
open WP.V5.GenuineChildCut WP.V5.ReindexedCut WP.V5.ActualCutFibres
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.CutComponentFamily
open scoped MatrixGroups UpperHalfPlane ENNReal BigOperators

variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  {H : HyperbolicCurveGeometry.{u, v, w} G} (A : AmbientRealization H)
  (hc : CompleteAmbient A) {SB : SourceBundle A hc} (W : ClassicalWPSource SB)
  (S : ClassicalBorderedSlices W) {g n r : ℕ} (D : MulticurveCutData n r)
  (st : ∀ c, WP.Stable (D.genus c) (D.boundaryCount c))

open scoped Classical in
/-- The signed Borel scalar on one actual child of the joint cut surface. -/
def cutPairSignedTest (f q : ℝ → ℝ) (T : ℝ) (c : Fin D.components)
    (p : CutModuli (W0 := W) (D := D) S st) : ℝ :=
  fullCorePairTotalSignedScalar (pieceReference W D st c) (zeroSlots D c) f q T
    ((cutModuliToTotal W S D st p).2 c)

open scoped Classical in
theorem measurable_cutPairSignedTest (f q : ℝ → ℝ) (T : ℝ)
    (hf : Measurable f) (hq : Measurable q) (c : Fin D.components) :
    Measurable (cutPairSignedTest A hc W S D st f q T c) :=
  (measurable_fullCorePairTotalSignedScalar (pieceReference W D st c)
      (zeroSlots D c) f q hf hq T).comp
    ((measurable_pi_apply c).comp
      (measurable_snd.comp (comap_measurable (cutModuliToTotal W S D st))))

open scoped Classical in
theorem cut_pair_signed_test_of_representedBy (f q : ℝ → ℝ) (T : ℝ)
    (p : CutModuli (W0 := W) (D := D) S st) (c : Fin D.components)
    (ρ : PieceRepresentation W D st p.1.val c) (hρ : representedBy W S D st p c ρ) :
    cutPairSignedTest A hc W S D st f q T c p =
      nativeFullCorePairSignedMoment f q T
        (representedCoreGroup (pieceReference W D st c) (D.boundaryLengths p.1.val c) ρ) := by
  unfold cutPairSignedTest cutModuliToTotal
  change (S.typeSource _ _ (st c)).toOriginal _
    (cutLengthFace D p.1 c).nonnegative (BorderedWP.toModuli ρ) = p.2 c at hρ
  let L := cutLengthFace D p.1 c
  let ref := pieceReference W D st c
  let e := (S.typeSource _ _ (st c)).toOriginal L.val L.nonnegative
  have hRead : e.symm (p.2 c) = BorderedWP.toModuli ρ :=
    (congrArg e.symm hρ.symm).trans (e.symm_apply_apply _)
  change fullCorePairTotalSignedScalar ref (zeroSlots D c) f q T
    (moduliSlice ref L (e.symm (p.2 c))) = _
  rw [hRead]
  rfl

open scoped Classical in
/-- The same signed test on that child is integrated against its original
WP slice. The joint kernel is the actual existing one from this source. -/
theorem cut_pair_signed_child_wp_integral_eq (f q : ℝ → ℝ) (T : ℝ)
    (hf : Measurable f) (hq : Measurable q) (c : Fin D.components) (x : PositiveLengths r) :
    let L := cutLengthFace D x c
    let J := S.joint (D.genus c) (D.boundaryCount c) (st c) (zeroSlots D c)
    (∫ Y : G.Moduli (D.genus c) (D.boundaryCount c) L.val,
        fullCorePairTotalSignedScalar (pieceReference W D st c) (zeroSlots D c) f q T
          (moduliSlice (pieceReference W D st c) L
            (((S.typeSource _ _ (st c)).toOriginal L.val L.nonnegative).symm Y))
        ∂G.wpMeasure (D.genus c) (D.boundaryCount c) L.val) =
      ∫ Y, fullCorePairTotalSignedScalar (pieceReference W D st c) (zeroSlots D c) f q T
        Y ∂J.kernel L :=
  actual_full_core_pair_signed_wp_slice_integral_eq
    (W.typeData _ _ (st c)) (S.typeSource _ _ (st c))
    f q hf hq T (cutLengthFace D x c) (S.joint _ _ (st c) (zeroSlots D c))

variable (L₀ : ℝ)
  (β : ∀ X : G.Moduli g n (fun _ => 0), Fin n ≃
    WP.Geometry.HyperbolicCusps.ParabolicCuspClass (chosenSourceLift (A.model g n X).surface).group)

set_option maxHeartbeats 3200000 in
-- The original child is reidentified with the physical cut and its deck coordinates.
open scoped Classical in
include SB in
private theorem known_actual_piece_signed_value (hg : WP.Stable g n)
    (p : ActualPoint A hc β D L₀) (c : Fin (actualDescriptor A hc β D L₀ p).components)
    (J : IntersectingPair (A.model g n p.1) → Set (A.model g n p.1).surface.Point)
    (hJ : ∀ p', ∃ P : SupportingPieceData (A.model g n p.1) {p'.val.1.val, p'.val.2.val},
      P.piece.point '' intrinsicInterior P.piece.model = J p')
    (f q : ℝ → ℝ) (T : ℝ) (Γ : WP.V5.Local.WordLines.CoreGroup)
    (C : CoreCoordinateRealization (actualPiece A hc β D L₀ p c).model.surface Γ.val) :
    nativeFullCorePairSignedMoment f q T Γ =
      unionPairFibre (A.model g n p.1) J
        ((actualPiece A hc β D L₀ p c).point ''
          intrinsicInterior (actualPiece A hc β D L₀ p c).model)
        f q T := by
  let B := A.model g n p.1
  let h := hc g n p.1
  let l := chosenSourceLift B.surface
  let κ := nativeTuple B h l p.2.val
  let hi := nativeTuple_injective B h l p.2.val
  let hs := nativeTuple_simple B h l p.2.val
  let hd := nativeTuple_disjoint B h l p.2.val
  let E := MarkedCut.orderedCut l.group κ
  let z := componentPoint B h l κ hi hs hd (β p.1) c
  let : DiscreteTopology l.group := source_lift_discrete B.surface l
  let : IsCancelSMul l.group ℍ := source_lift_free B.surface l
  have hz : z ∈ cutOpen l.group E := GlobalFactory.lift_mem l.group _ _
  exact actual_cut_signed_pair_core_value_eq_union_fibre B h (SB.regularity g n hg p.1) l E
    (MarkedCut.orderedCut_simple l.group κ hs) (MarkedCut.orderedCut_disjoint l.group κ hd)
    z hz J hJ f q T Γ C

set_option maxHeartbeats 3200000 in
-- The decoder compares both sides in the same marked WP child.
open scoped Classical in
/-- The actual child decoder reads the signed Borel WP statistic as the
same ambient union-carrier fibre, on every original piece simultaneously. -/
theorem cutPairSignedTest_decode
    (hg : WP.Stable g n)
    (J : ∀ X : G.Moduli g n (fun _ => 0),
      IntersectingPair (A.model g n X) → Set (A.model g n X).surface.Point)
    (hJ : ∀ X p, ∃ P : SupportingPieceData (A.model g n X) {p.val.1.val, p.val.2.val},
      P.piece.point '' intrinsicInterior P.piece.model = J X p)
    (F : ∀ p : ActualPoint A hc β D L₀, PieceTuple (G := G) D (actualLengths A hc β D L₀ p).val)
    (hF : PointwiseReindexedFamily A hc β D L₀ W S st F)
    (p : ActualPoint A hc β D L₀) :
    ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D L₀ p) D,
      ∀ (c : Fin (actualDescriptor A hc β D L₀ p).components) (f q : ℝ → ℝ) (T : ℝ),
        cutPairSignedTest A hc W S D st f q T (a.vertexEquiv c) (decode A hc β D L₀ W S st F p) =
          unionPairFibre (A.model g n p.1) (J p.1)
            ((actualPiece A hc β D L₀ p c).point ''
              intrinsicInterior (actualPiece A hc β D L₀ p c).model)
            f q T := by
  obtain ⟨a,ha⟩ := hF p
  refine ⟨a,fun c f q T => ?_⟩
  obtain ⟨ρ,C,hρ,_⟩ := ha c
  let t := decode A hc β D L₀ W S st F p
  let ref := pieceReference W D st (a.vertexEquiv c)
  have hr : representedBy W S D st t (a.vertexEquiv c) ρ := hρ
  exact (cut_pair_signed_test_of_representedBy A hc W S D st f q T t (a.vertexEquiv c) ρ hr).trans
    (known_actual_piece_signed_value A hc (SB := SB) D L₀ β hg p c (J p.1) (hJ p.1) f q T
      (representedCoreGroup ref (D.boundaryLengths t.1.val (a.vertexEquiv c)) ρ) C)

set_option maxHeartbeats 3200000 in
-- The original child family and signed fibre use dependent cut and WP slice data.
open scoped Classical in
/-- One actual supporting family and one real WP child decoder work for
every signed pair test. Each child retains its own original WP integral. -/
theorem actual_original_cut_pair_wp_fibre_readout
    (hg : WP.Stable g n) (hβ : SourceLabelsAgree A hc β W hg)
    (h11 : (g, n) ≠ (1, 1)) (h20 : (g, n) ≠ (2, 0))
    (hConn : D.ConnectedWithin Finset.univ)
    (hEuler : (∑ c, D.genus c) + r + 1 = g + D.components) :
    ∃ (J : ∀ X : G.Moduli g n (fun _ => 0),
        IntersectingPair (A.model g n X) → Set (A.model g n X).surface.Point)
      (F : ∀ p : ActualPoint A hc β D L₀, PieceTuple (G := G) D (actualLengths A hc β D L₀ p).val),
      (∀ X p, ∃ P : SupportingPieceData (A.model g n X) {p.val.1.val, p.val.2.val},
        P.piece.point '' intrinsicInterior P.piece.model = J X p ∧
        P.piece.model.surface.area univ ≤ ENNReal.ofReal
          (2 * ((A.model g n X).curves.length p.val.1.val +
            (A.model g n X).curves.length p.val.2.val)) ∧
        boundaryLength P.piece.boundary ≤
          2 * ((A.model g n X).curves.length p.val.1.val +
            (A.model g n X).curves.length p.val.2.val)) ∧
      DisintegrationConclusions A hc β D L₀ W S st F ∧
      (∀ p : ActualPoint A hc β D L₀,
        ∃ a : MulticurveCutData.Isomorphism (actualDescriptor A hc β D L₀ p) D,
          ∀ (c : Fin (actualDescriptor A hc β D L₀ p).components) (f q : ℝ → ℝ) (T : ℝ),
            cutPairSignedTest A hc W S D st f q T (a.vertexEquiv c)
              (decode A hc β D L₀ W S st F p) =
              unionPairFibre (A.model g n p.1) (J p.1)
                ((actualPiece A hc β D L₀ p c).point ''
                  intrinsicInterior (actualPiece A hc β D L₀ p c).model)
                f q T) ∧
      ∀ (f q : ℝ → ℝ) (T : ℝ), Measurable f → Measurable q →
        ∀ (c : Fin D.components) (x : PositiveLengths r),
        let L := cutLengthFace D x c
        let K := S.joint (D.genus c) (D.boundaryCount c) (st c) (zeroSlots D c)
        (∫ Y : G.Moduli (D.genus c) (D.boundaryCount c) L.val,
          fullCorePairTotalSignedScalar (pieceReference W D st c) (zeroSlots D c) f q T
            (moduliSlice (pieceReference W D st c) L
              (((S.typeSource _ _ (st c)).toOriginal L.val L.nonnegative).symm Y))
          ∂G.wpMeasure (D.genus c) (D.boundaryCount c) L.val) =
            ∫ Y, fullCorePairTotalSignedScalar (pieceReference W D st c) (zeroSlots D c) f q T
              Y ∂K.kernel L := by
  have hCarriers (X : G.Moduli g n (fun _ => 0)) :=
    exists_intersecting_pair_carriers (A.model g n X) (hc g n X)
      (chosenSourceLift (A.model g n X).surface)
  choose SP J hJ using hCarriers
  obtain ⟨F,hF,hD⟩ := actual_genuine_child_integration A hc W S D L₀ β st hg hβ h11 h20 hConn hEuler
  refine ⟨(fun X p => (J X p).val),F,hJ,hD,?_,?_⟩
  · intro p
    refine cutPairSignedTest_decode A hc W S D st L₀ β hg (fun X q => (J X q).val) ?_ F hF p
    intro X q
    obtain ⟨P,hImage,_,_⟩ := hJ X q
    exact ⟨P,hImage⟩
  · intro f q T hf hq c x
    exact cut_pair_signed_child_wp_integral_eq A hc W S D st f q T hf hq c x

end WP.V5.NSSecond
