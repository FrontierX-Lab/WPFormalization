import Papers.WP.Proof.Geometry.ConnectedCutCarrier.SourceCut

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCut
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u, v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))

local instance : DiscreteTopology l.group :=
  WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ :=
  WP.V5.Stage1.CoherentLift.source_lift_free B.surface l

variable (F : Finset B.curves.Primitive)
  (hs : ∀ γ ∈ F, Set.InjOn (B.surface.project ∘ (B.curves.representative γ).axis)
    (Ico 0 (B.curves.length γ)))
  (hd : ∀ γ ∈ F, ∀ δ ∈ F, γ ≠ δ → Disjoint (B.curves.trace γ) (B.curves.trace δ))
  (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group
    (WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F))

local notation "FSL" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut B.surface hc B.curves l F
local notation "HS" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_simple B.surface hc B.curves l F hs
local notation "HD" => WP.V5.Stage1.PrimitiveTransport.mappedFiniteCut_disjoint B.surface hc B.curves l F hd
local notation "HF" => WP.V5.Stage1.CoherentLift.source_lift_finite_area B.surface hc l
local notation "SLP" => FiniteCut.IntrinsicBoundary.intrinsicPiece l.group FSL z hz HF HS HD
local notation "Q" => WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F hs hd z hz
local notation "E" => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l

/-- The new original-universe piece is the SAME actual projected cut chamber,
not an independently selected intrinsic model with matching scalar labels. -/
theorem sourcePiece_chamber_image :
    (Q).point '' intrinsicInterior (Q).model =
      (E) '' FiniteCut.ambientComponentImage l.group FSL z := by
  calc
    _ = (E) '' ((SLP).point '' intrinsicInterior (SLP).model) :=
      WP.V5.Stage1.IntrinsicULift.sourcePiece_image B hc l SLP
    _ = _ := congrArg (fun K : Set (OrbitSurface l.group) => (E) '' K)
      (FiniteCut.IntrinsicBoundary.ambient_image_interior l.group FSL z hz HF HS HD)

/-- A whole original connected carrier, avoiding the actual cut, is contained
in the ONE genuine source piece selected by any actual lift of one point. -/
theorem preconnected_carrier_subset_piece (K : Set B.surface.Point)
    (hK : IsPreconnected K) (havoid : K ⊆ (carrier B F)ᶜ)
    (hbase : B.surface.project z ∈ K) :
    K ⊆ (Q).point '' intrinsicInterior (Q).model := by
  let KSL : Set (OrbitSurface l.group) := (E) ⁻¹' K
  have hp : IsPreconnected KSL := (E).toHomeomorph.isPreconnected_preimage.mpr hK
  have hsub : KSL ⊆ FiniteCut.GlobalFactory.complement l.group FSL := by
    intro q hq
    exact (source_cut_complement_preimage B hc l F) ▸ (havoid hq)
  have hbaseSL : OrbitSurface.projection l.group z ∈ KSL := hbase
  have hcont := preconnected_subset_ambientComponent l.group FSL z hz KSL hp hsub hbaseSL
  intro q hq
  rw [sourcePiece_chamber_image]
  refine ⟨(E).symm q, hcont ?_, (E).apply_symm_apply q⟩
  change (E) ((E).symm q) ∈ K
  simpa only [IsometryEquiv.apply_symm_apply] using hq

omit z hz in
include hc l hs hd in
/-- An ACTUAL creator with genuine region and boundary semantics, independent
of SupportingPieceClassics or a desired support-existence field. Hull
minimality and surviving-RN-cycle identification remain separate. -/
theorem exists_actual_piece_containing_carrier (K : Set B.surface.Point)
    (hK : IsPreconnected K) (hne : K.Nonempty) (havoid : K ⊆ (carrier B F)ᶜ) :
    ∃ P : IntrinsicPiece B, IntrinsicRegionData B P ∧ IntrinsicBoundaryData B P ∧
      K ⊆ P.point '' intrinsicInterior P.model := by
  obtain ⟨p, hp⟩ := hne
  obtain ⟨z, _, hz⟩ := B.surface.surjective_on_domain p
  have hcut : z ∈ FiniteCut.cutOpen l.group FSL :=
    (source_projection_cutOpen_iff B hc l F z).mp (hz.symm ▸ havoid hp)
  refine ⟨WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F hs hd z hcut,
    WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece_region B hc l F hs hd z hcut,
    WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece_boundaryData B hc l F hs hd z hcut, ?_⟩
  exact preconnected_carrier_subset_piece B hc l F hs hd z hcut K hK havoid (hz.symm ▸ hp)

end WP.V5.Stage1.ConnectedCut
