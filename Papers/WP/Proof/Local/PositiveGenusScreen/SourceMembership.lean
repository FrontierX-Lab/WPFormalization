import Papers.WP.Proof.Local.PositiveGenusScreen.LiftedMembership
import Papers.WP.Proof.Local.PreassignedCut.NativeImages

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1600000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Pointwise
namespace WP.V5.Local.PositiveGenusScreen
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation
open WP.V5.Stage1.CoherentLift WP.V5.PreassignedCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.RegionCompletion

/-- The literal preimage of an actual source cut component lies in the
actual upstairs cut complement, including all original boundary traces. -/
theorem actual_source_image_preimage_subset_cutOpen
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (l : SL2Lift (sourceDeck B.surface))
    (F : Finset (Classes.Primitive l.group)) (w : ℍ) :
    B.surface.project ⁻¹' sourceImage B hc l F w⊆cutOpen l.group F := by
  let := source_lift_discrete B.surface l
  let := source_lift_free B.surface l
  intro x hx
  obtain ⟨q,hq,hqx⟩:=hx
  have he : q=OrbitSurface.projection l.group x:=
    (sourceIsometry B.surface hc l).injective
      (hqx.trans (sourceIsometry_projection B.surface hc l x).symm)
  rw [he] at hq
  exact ambient_preimage_subset_cutOpen l.group F w hq

/-- An original based generator carried by ONE actual lifted support lies
in the actual cut matrix group whenever that SAME support lies in the cut's
actual source image. No H=K, axis-containment or genus field is supplied. -/
theorem original_support_generator_mem_actual_cut
    (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
    (h : DeckRegularity B.surface) (l : SL2Lift (sourceDeck B.surface))
    (F : Finset (Classes.Primitive l.group)) (w : ℍ)
    (Y : Set B.surface.Point) (hY : Y⊆sourceImage B hc l F w)
    (z : ℍ) (hz : B.surface.project z∈Y) (gamma : l.group)
    (hgamma : (l.equivalence gamma:PSL2)∈
      (MulAction.stabilizer (Deck (sourceGroup B.surface h))
        (connectedComponentIn (B.surface.project ⁻¹' Y) z)).map
        (sourceGroup B.surface h).val.group.subtype) :
    (gamma:SL(2,ℝ))∈pieceGroup l.group F z := by
  apply actual_psl_component_stabilizer_mem_pieceGroup (sourceGroup B.surface h) l F
    (B.surface.project ⁻¹' Y) z hz ?_ gamma hgamma
  exact (preimage_mono hY).trans (actual_source_image_preimage_subset_cutOpen B hc l F w)

end WP.V5.Local.PositiveGenusScreen
