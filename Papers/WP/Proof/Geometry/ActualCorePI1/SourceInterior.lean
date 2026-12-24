import Papers.WP.Proof.Geometry.ActualCorePI1.IntrinsicInterior
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Piece

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology
namespace WP.V5.Stage1.CorePI1
open Set WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l
variable (F : Finset (Classes.Primitive l.group))
  (hs : ∀ c ∈ F, Set.InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
  (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F)
local notation "HF" => CoherentLift.source_lift_finite_area B.surface hc l
local notation "P₀" => FiniteCut.IntrinsicBoundary.intrinsicPiece l.group F z hz HF hs hd
local notation "P" => IntrinsicULift.sourcePiece B hc l P₀
local notation "E" => CoherentLift.sourceIsometry B.surface hc l

/-- The actual original intrinsic interior maps homeomorphically to the
SAME original ambient component image, via the proved full source isometry. -/
def sourceCutInteriorComponentHomeomorph :
    intrinsicInterior (P).model ≃ₜ (E) '' FiniteCut.ambientComponentImage l.group F z :=
  (liftedInteriorHomeomorph.{u,v} (P₀).model).trans
    ((finiteCutInteriorAmbientHomeomorph l.group HF F hs hd z hz).trans
      ((E).toHomeomorph.image (FiniteCut.ambientComponentImage l.group F z)))

/-- The exact original intrinsic point map is a genuine homeomorphism
on its ENTIRE true interior onto its actual image. This is an actual
constructor theorem, not an arbitrary partial-interface instance. -/
def sourceCutInteriorPointHomeomorph :
    intrinsicInterior (P).model ≃ₜ (P).point '' intrinsicInterior (P).model := by
  have he : (P).point '' intrinsicInterior (P).model =
      (E) '' FiniteCut.ambientComponentImage l.group F z := by
    rw [IntrinsicULift.sourcePiece_image]
    change (E) '' (FiniteCut.closedPieceAmbientMap l.group F z ''
      intrinsicInterior (FiniteCut.OriginalBD.borderedGeometry l.group F z hz HF hs hd)) = _
    rw [FiniteCut.IntrinsicBoundary.ambient_image_interior]
  exact (sourceCutInteriorComponentHomeomorph B hc l F hs hd z hz).trans (Homeomorph.setCongr he.symm)

theorem sourceCutInteriorPointHomeomorph_apply (p : intrinsicInterior (P).model) :
    (sourceCutInteriorPointHomeomorph B hc l F hs hd z hz p).val = (P).point p.val := rfl

end WP.V5.Stage1.CorePI1
