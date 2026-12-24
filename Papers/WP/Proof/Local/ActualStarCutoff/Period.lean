import Papers.WP.Proof.Local.PreassignedCut.NativeZero
import Papers.WP.Proof.Geometry.OriginalMarkedCut.EndLabels
import Papers.WP.Proof.Geometry.OriginalMarkedCut.Orientation

/-! Exact source period cutoff for a TRUE native cut and its CURRENT
star child. No weak T.cut tag or alternate record is used. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 2500000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical BigOperators
namespace WP.V5.ActualStarCutoff
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Joint WP.V5.Stage1.CoherentLift
open WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.FinitePrimitive
open WP.V5.Local.WordClusters WP.V5.Local.FilledComponent
open WP.V5.CarrierCut WP.V5.PreassignedCut WP.V5.SupportCreator
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge
open WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(h:DeckRegularity B.surface)
 (l:SL2Lift (sourceDeck B.surface))
local instance cutoffLiftDiscrete : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance cutoffLiftFree : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {r n:ℕ}(kappa:Fin r→Classes.Primitive l.group)(hi:Function.Injective kappa)
 (hs:∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
   (Ico 0 (Classes.length l.group (kappa i))))
 (hd:∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
 (beta:Fin n≃ParabolicCuspClass l.group)
 (c:Fin (cutData B hc l kappa hi hs hd beta).components)
 (hStar:∀e:Fin r,∃b:Fin 2,(cutData B hc l kappa hi hs hd beta).edgeVertex (e,b)=c)
local notation "P"=>pieceAt B hc l kappa hi hs hd beta c

include hStar in
/-- A bounded SAME physical support controls EVERY incident edge of the
CURRENT true cut. Full traces and actual primitive membership produce the
period identity; repeated physical boundary images retain their formal slots. -/
theorem edge_length_le_of_bounded_image (R:ℝ)(j:ℕ)
 (hb:BoundedSupportImage B hc h l R j ((P).point '' intrinsicInterior (P).model))
 (e:Fin r) : B.curves.length (sourceCurve B hc l kappa e)≤4*R*(2*(j:ℝ)+(2*(j:ℝ))^2) := by
 obtain ⟨W,D,s,hY,hperim⟩:=hb
 let Q:=clusterSupport B hc h W D (originalSupportingPieces B hc l) s.val s.property
 obtain ⟨b,hb⟩:=hStar e
 let q:Fin (P).model.boundaries:=(halfSideEquiv B hc l kappa hi hs hd beta c).symm ⟨(e,b),hb⟩
 have he:((halfSideEquiv B hc l kappa hi hs hd beta c q).val.1)=e:=
   congrArg (fun t:{t:Fin r×Fin 2 // (cutData B hc l kappa hi hs hd beta).edgeVertex t=c}=>t.val.1)
     ((halfSideEquiv B hc l kappa hi hs hd beta c).apply_symm_apply ⟨(e,b),hb⟩)
 have hclass:(P).primitiveProjection ((P).boundary.curve q)=sourceCurve B hc l kappa e:=by
   rw [boundary_eq,he]
 have hTrace:B.curves.trace (sourceCurve B hc l kappa e)⊆
     frontier (Q.piece.point '' intrinsicInterior Q.piece.model):=by
   intro p hp
   have hfr:p∈frontier ((P).point '' intrinsicInterior (P).model):=by
     rw [(pieceAt_region B hc l kappa hi hs hd beta c).frontier_image]
     exact mem_iUnion.mpr ⟨q,hclass.symm ▸ hp⟩
   rw [hY] at hfr
   exact hfr
 rw [boundaryCatalogue_frontier B Q.piece Q.region] at hTrace
 have hm:=source_primitive_mem_cut B hc l (boundaryCatalogue B Q.piece)
   (boundaryCatalogue_simple B Q.piece)
   (fun gamma hg delta hd hne=>boundaryCatalogue_disjoint B Q.piece Q.boundary gamma delta hg hd hne)
   (sourceCurve B hc l kappa e) hTrace
 obtain ⟨q',_,hq'⟩:=Finset.mem_image.mp hm
 calc
  _=Q.piece.model.curves.length (Q.piece.boundary.curve q'):=by rw [←hq',Q.piece.length_preserved]
  _≤boundaryLength Q.piece.boundary:=Finset.single_le_sum
    (fun t _=>(Q.piece.model.curves.representative (Q.piece.boundary.curve t)).period_pos.le) (Finset.mem_univ q')
  _≤_:=hperim

end WP.V5.ActualStarCutoff
