import Papers.WP.Proof.Local.PositiveGenusScreen.SourceMembership
import Papers.WP.Proof.Local.PositiveGenusCore.PrimitivePair

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1800000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.PositiveGenusScreen
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortLoopStraighteningGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut WP.V5.Local.PositiveCoreGenus
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut
open WP.V5.Local.ConformalWitness.IntersectionCandidate

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
local instance screenLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance screenLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l

/-- Original simple once-crossing generators carried by one genuine lifted
support force the SAME actual finite-cut component's geometric genus positive.
Its cut membership and all original axis-containment/boundary exclusions are
proved internally. No equality H=K or native genus input is used. -/
theorem original_support_once_pair_positive_cut_genus
    (F : Finset (Classes.Primitive l.group)) (w : ℍ)
    (hS : ∀c∈F,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
      (Ico 0 (Classes.length l.group c)))
    (hD : ∀c∈F,∀d∈F,c≠d→Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
    (Y : Set B.surface.Point) (hY : Y⊆sourceImage B hc l F w)
    (z : ℍ) (hz : B.surface.project z∈Y)
    (H : Subgroup PSL2)
    (hCarry : H≤(MulAction.stabilizer (Deck (sourceGroup B.surface h))
      (connectedComponentIn (B.surface.project ⁻¹' Y) z)).map
        (sourceGroup B.surface h).val.group.subtype)
    (a b : PrimitiveAxis (DeckGroup l.group) univ)
    (ha : (l.equivalence ((deckEquiv l.group).symm a.deck):PSL2)∈H)
    (hb : (l.equivalence ((deckEquiv l.group).symm b.deck):PSL2)∈H)
    (hsa : (FreeLoops.primitiveLoop l.group a).Simple)
    (hsb : (FreeLoops.primitiveLoop l.group b).Simple)
    (hCross : SingleCrossing (FreeLoops.primitiveLoop l.group a) (FreeLoops.primitiveLoop l.group b)) :
    let hzCut : z∈cutOpen l.group F:=actual_source_image_preimage_subset_cutOpen B hc l F w (hY hz)
    0<(OriginalBD.borderedGeometry l.group F z hzCut
      (source_lift_finite_area B.surface hc l) hS hD).genus := by
  apply actual_primitive_crossing_forces_positive_cut_genus l.group F z _ _ hS hD a b
  · exact original_support_generator_mem_actual_cut B hc h l F w Y hY z hz _ (hCarry ha)
  · exact original_support_generator_mem_actual_cut B hc h l F w Y hY z hz _ (hCarry hb)
  · exact hsa
  · exact hsb
  · exact hCross

end WP.V5.Local.PositiveGenusScreen
