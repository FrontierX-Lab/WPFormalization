import Papers.WP.Proof.Geometry.ActualCoreLoopPrimitive.CutClasses
import Papers.WP.Proof.Geometry.SourceLoopStraightening.Primitive
import Papers.WP.Proof.Geometry.IntrinsicUniverseLift.Piece
import Papers.WP.Proof.Topology.ActualFiniteCutOriginalIntrinsicPiece

noncomputable section
set_option backward.isDefEq.respectTransparency false
universe u v
open scoped UpperHalfPlane MatrixGroups Topology Classical
namespace WP.V5.Stage1.CoreLoopPrimitive
open Set WP.External.HyperbolicPacking WP.External.ShortLoopStraighteningGeometry
open WP.External.ShortFillingGeometry WP.Critical.ShortConfiguration
open WP.V5.Local WP.V5.Local.Joint WP.Geometry.HyperbolicModel PrimitiveAxisBridge ConvexDomain

variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain = univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance sourceLiftDiscrete : DiscreteTopology l.group := CoherentLift.source_lift_discrete B.surface l
local instance sourceLiftFree : IsCancelSMul l.group ℍ := CoherentLift.source_lift_free B.surface l

variable (F : Finset (Classes.Primitive l.group)) (z : ℍ) (hz : z ∈ FiniteCut.cutOpen l.group F)
  (hs : ∀ c ∈ F, InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group c).axis)
    (Ico 0 (Classes.length l.group c)))
  (hd : ∀ c ∈ F, ∀ d ∈ F, c ≠ d → Disjoint (Classes.trace l.group c) (Classes.trace l.group d))
local notation "K" => FiniteCut.pieceGroup l.group F z
local notation "C" => FiniteCut.pieceDomain l.group F z
local notation "P" => IntrinsicULift.sourcePiece B hc l (FiniteCut.IntrinsicBoundary.intrinsicPiece
  l.group F z hz (CoherentLift.source_lift_finite_area B.surface hc l) hs hd)

/-- The native loop is identified with the ACTUAL original primitive class,
in the SAME original-universe finite-cut completion, including boundary axes.
No merely essential/peripheral loop or arbitrary representation is substituted. -/
theorem exists_sourceCut_class_of_loop (f : ClosedLoop (OrbitSurface K))
    (δ : B.curves.Primitive)
    (hhom : (SourceLoops.mapLoop (CoherentLift.sourceIsometry B.surface hc l)
      (ClosedLoop.postcompose f (SubgroupLoops.inclusion K l.group
        (FiniteCut.pieceGroup_le l.group F z)))).UnorientedFreelyHomotopic (primitiveLoop B δ)) :
    ∃ c : Classes.Primitive K,
      (P).primitiveProjection (ULift.up c) = δ ∧
      ∃ a : PrimitiveAxis (DeckGroup K) C,
        Classes.classOf K (forgetAxis K C a) = c ∧
        f.FreelyHomotopic (FreeLoops.primitiveLoop K (forgetAxis K C a)) := by
  have hSL := SourceLoops.mapLoop_unoriented (CoherentLift.sourceIsometry B.surface hc l).symm hhom
  rw [SourceLoops.mapLoop_symm_mapLoop, SourceLoops.pull_source_primitiveLoop] at hSL
  obtain ⟨c, hImage, a, ha, hf⟩ := exists_cut_class_of_ambient_loop l.group F z hz hs hd f
    (CoherentLift.axisToSL B.surface l (B.curves.representative δ)) hSL
  refine ⟨c, ?_, a, ha, hf⟩
  change (CoherentLift.primitiveEquiv B.surface hc B.curves l).symm
    (FiniteCut.IntrinsicBoundary.ambientPrimitiveImage l.group F z hz hs hd c) = δ
  rw [hImage]
  exact (CoherentLift.primitiveEquiv B.surface hc B.curves l).symm_apply_apply δ

end WP.V5.Stage1.CoreLoopPrimitive
