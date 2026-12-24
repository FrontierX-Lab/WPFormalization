import Papers.WP.Proof.Geometry.ConnectedCutCarrier.Interior

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Stage1.ConnectedCut
open Set
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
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
local notation "SLB" => FiniteCut.OriginalBD.borderedGeometry l.group FSL z hz HF HS HD
local notation "Q" => WP.V5.Stage1.IntrinsicULift.sourceFiniteCutPiece B hc l F hs hd z hz
local notation "E" => WP.V5.Stage1.CoherentLift.sourceIsometry B.surface hc l

include hc l hs hd z hz

/-- The point restriction is a TRUE homeomorphism onto the original ambient
open piece image. Its inverse is constructed from the actual cut quotients. -/
def sourcePieceInteriorHomeomorph :
    intrinsicInterior (Q).model ≃ₜ (Q).point '' intrinsicInterior (Q).model :=
  (upliftInteriorHomeomorph.{u, v} SLB).trans
    ((slPieceInteriorHomeomorph l.group FSL z hz HF HS HD).trans
      (((E).toHomeomorph.image (FiniteCut.ambientComponentImage l.group FSL z)).trans
        (Homeomorph.setCongr (sourcePiece_chamber_image B hc l F hs hd z hz).symm)))

theorem sourcePieceInteriorHomeomorph_point (p : intrinsicInterior (Q).model) :
    (sourcePieceInteriorHomeomorph B hc l F hs hd z hz p).val = (Q).point p.val := rfl

/-- Actual continuous lifting of a whole carrier into the SAME created
intrinsic piece. No fundamental-group surjectivity is assumed or asserted. -/
def carrierLift (K : Set B.surface.Point)
    (hK : IsPreconnected K) (havoid : K ⊆ (carrier B F)ᶜ)
    (hbase : B.surface.project z ∈ K) : C(K, (Q).model.surface.Point) where
  toFun p := ((sourcePieceInteriorHomeomorph B hc l F hs hd z hz).symm
    ⟨p.val, preconnected_carrier_subset_piece B hc l F hs hd z hz K hK havoid hbase p.property⟩).val
  continuous_toFun := continuous_subtype_val.comp
    ((sourcePieceInteriorHomeomorph B hc l F hs hd z hz).symm.continuous.comp
      (continuous_subtype_val.subtype_mk _))

theorem carrierLift_interior (K : Set B.surface.Point)
    (hK : IsPreconnected K) (havoid : K ⊆ (carrier B F)ᶜ)
    (hbase : B.surface.project z ∈ K) (p : K) :
    carrierLift B hc l F hs hd z hz K hK havoid hbase p ∈ intrinsicInterior (Q).model :=
  ((sourcePieceInteriorHomeomorph B hc l F hs hd z hz).symm
    ⟨p.val, preconnected_carrier_subset_piece B hc l F hs hd z hz K hK havoid hbase p.property⟩).property

theorem carrierLift_ambient (K : Set B.surface.Point)
    (hK : IsPreconnected K) (havoid : K ⊆ (carrier B F)ᶜ)
    (hbase : B.surface.project z ∈ K) (p : K) :
    (Q).point (carrierLift B hc l F hs hd z hz K hK havoid hbase p) = p.val := by
  let H := sourcePieceInteriorHomeomorph B hc l F hs hd z hz
  let q : (Q).point '' intrinsicInterior (Q).model :=
    ⟨p.val, preconnected_carrier_subset_piece B hc l F hs hd z hz K hK havoid hbase p.property⟩
  exact (sourcePieceInteriorHomeomorph_point B hc l F hs hd z hz (H.symm q)).symm.trans
    (congrArg Subtype.val (H.apply_symm_apply q))

end WP.V5.Stage1.ConnectedCut
