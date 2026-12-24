import Papers.WP.Proof.Spectral.Huang.RecordSource.ActualTypedCarrierOrder
import Papers.WP.Proof.Local.CutLabellingCovariance.Sides
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Pants

/-! The fixed-type selector is measurable through the existing finite
descriptor partition and is unchanged by complete half-edge relabelling. -/

noncomputable section
set_option autoImplicit false
set_option warningAsError true
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

universe u v
namespace WP.V5.Spectral.TypedCarrier

open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortFullFillingGeometry WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.WindowRecords WP.V5.RootedWindows WP.V5.OrbitalWindow
open WP.V5.BoundedCodes WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.CutComponentFamily
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut WP.Geometry.HyperbolicCusps
open WP.Critical.CutGraphData
open scoped UpperHalfPlane MatrixGroups ENNReal BigOperators

open scoped _root_.Classical in
/-- Literal type fields on the original physical star-cut descriptor. -/
def carrierTypeMatch {n r : ℕ} (D : MulticurveCutData n r) (c : Fin D.components)
    (h a k : ℕ) : Prop :=
  1 < D.components ∧ D.genus c = h ∧ cuspCount D c = a ∧ degree D c = k

open scoped _root_.Classical in
/-- The selected physical type is independent of an ordering of the
complementary components or a change of orientation of the same cut. -/
theorem carrierTypeMatch_iso {n r : ℕ} {D E : MulticurveCutData n r}
    (I : D.Isomorphism E) (c : Fin D.components) (h a k : ℕ) :
    carrierTypeMatch D c h a k ↔ carrierTypeMatch E (I.vertexEquiv c) h a k := by
  have hCard : D.components = E.components := by
    simpa only [Fintype.card_fin] using Fintype.card_congr I.vertexEquiv
  have hCusp : cuspCount D c = cuspCount E (I.vertexEquiv c) := by
    unfold cuspCount
    apply Fintype.card_congr ((Equiv.refl (Fin n)).subtypeEquiv ?_)
    intro i
    change D.cuspVertex i = c ↔ E.cuspVertex i = I.vertexEquiv c
    rw [← I.cusp_eq i]
    exact I.vertexEquiv.injective.eq_iff.symm
  have hDegree : degree D c = degree E (I.vertexEquiv c) := by
    apply Fintype.card_congr (WP.V5.CutLabCovariance.sideEquiv I c)
  unfold carrierTypeMatch
  rw [hCusp, hDegree, ← I.genus_eq c]
  exact and_congr (Iff.of_eq (congrArg (fun j : ℕ => 1 < j) hCard)) Iff.rfl

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = Set.univ)
    (l : SL2Lift (sourceDeck B.surface)) {n r : ℕ} (beta : Fin n ≃ ParabolicCuspClass l.group)

set_option maxHeartbeats 0 in
-- The canonical record and ordered window compare their dependent cut data.
open scoped _root_.Classical in
/-- The canonical record of an actual ordered cut selects the same genus,
old cusp count, complete slot count and proper exterior on its original
physical window. -/
theorem canonical_record_type_eq_descriptor (W : ℝ) (s : OrderedRoot B hc l beta r W)
    (h a k : ℕ) :
    originalCarrierRecordMatches B hc l beta (canonicalRecord B hc l beta s) h a k ↔
      carrierTypeMatch (descriptor B hc l beta s.1) s.2.val h a k := by
  let q := canonicalRecord B hc l beta s
  let d := descriptor B hc l beta s.1
  let d' := recordDescriptor B hc l q.catalogue q.simple q.disjoint beta
  have hCard : d.components = d'.components := by
    let e := rootEquiv B hc l (nativeTuple B hc l s.1) (nativeTuple_injective B hc l s.1)
      (nativeTuple_simple B hc l s.1) (nativeTuple_disjoint B hc l s.1)
      (nativeEdges B hc l (windowCatalogue B s.1))
      (nativeEdges_injective B hc l (windowCatalogue B s.1))
      (nativeEdges_simple B hc l (windowCatalogue B s.1) (window_catalogue_simple B s.1))
      (nativeEdges_disjoint B hc l (windowCatalogue B s.1) (window_catalogue_disjoint B s.1))
      beta (canonicalCutEq B hc l s.1)
    exact (Fintype.card_fin d.components).symm.trans ((Fintype.card_congr e).trans
      (Fintype.card_fin d'.components))
  have hPiece := recordPiece_eq_windowPiece B hc l beta q s.1 rfl
  change recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root =
    piece B hc l beta (fromUnlabelled B hc l beta (toUnlabelled B hc l beta s)).1
      (fromUnlabelled B hc l beta (toUnlabelled B hc l beta s)).2.val at hPiece
  rw [fromUnlabelled_toUnlabelled] at hPiece
  change (1 < d'.components ∧
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.genus = h ∧
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.cusps = a ∧
      (recordPiece B hc l q.catalogue q.simple q.disjoint beta q.root).model.boundaries = k) ↔ _
  rw [hPiece, ← hCard]
  have hGen := pieceAt_genus B hc l (nativeTuple B hc l s.1) (nativeTuple_injective B hc l s.1)
    (nativeTuple_simple B hc l s.1) (nativeTuple_disjoint B hc l s.1) beta s.2.val
  have hC := pieceAt_cusps B hc l (nativeTuple B hc l s.1) (nativeTuple_injective B hc l s.1)
    (nativeTuple_simple B hc l s.1) (nativeTuple_disjoint B hc l s.1) beta s.2.val
  have hK := pieceAt_boundaries B hc l (nativeTuple B hc l s.1) (nativeTuple_injective B hc l s.1)
    (nativeTuple_simple B hc l s.1) (nativeTuple_disjoint B hc l s.1) beta s.2.val
  change (piece B hc l beta s.1 s.2.val).model.genus = d.genus s.2.val at hGen
  change (piece B hc l beta s.1 s.2.val).model.cusps = cuspCount d s.2.val at hC
  change (piece B hc l beta s.1 s.2.val).model.boundaries = degree d s.2.val at hK
  rw [hGen, hC, hK]
  rfl

end WP.V5.Spectral.TypedCarrier
