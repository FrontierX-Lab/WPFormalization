import Papers.WP.Proof.Local.DisjointCarriers.ActualPair
import Papers.WP.Proof.Local.BoundedCarrierCounting.Counts

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.DisjointCarriers
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.Local.CutSimplicity
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CarrierCut
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ)
  (l : SL2Lift (sourceDeck B.surface))
local instance : DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance : IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)

/-- SAME-image physical area bounds ANY genuine actual child root, including
one in the common two-carrier cut; no perimeter/Euler implication is used. -/
theorem actual_child_cap_of_physical_budget (SP : SupportingPieceClassics B hc) (A W : ℝ)
    (Y : PhysicalBoundedCarrier B hc SP A W) {r : ℕ}
    (kappa : Fin r→Classes.Primitive l.group) (hi : Function.Injective kappa)
    (hs : ∀i,InjOn (OrbitSurface.projection l.group ∘ (Classes.representative l.group (kappa i)).axis)
      (Ico 0 (Classes.length l.group (kappa i))))
    (hd : ∀i j,i≠j→Disjoint (Classes.trace l.group (kappa i)) (Classes.trace l.group (kappa j)))
    (c : Fin (cutData B hc l kappa hi hs hd beta).components)
    (hY : Y.val.val=(pieceAt B hc l kappa hi hs hd beta c).point ''
      intrinsicInterior (pieceAt B hc l kappa hi hs hd beta c).model) :
    2*(cutData B hc l kappa hi hs hd beta).genus c+
      (cutData B hc l kappa hi hs hd beta).boundaryCount c≤JointTopology.eulerCap A+2:=by
  obtain ⟨Q,QD,_QB,hQ,hA,_hW⟩:=Y.property
  let C:=pieceAt B hc l kappa hi hs hd beta c
  have hArea : C.model.surface.area univ≤ENNReal.ofReal A:=by
    calc
      _=B.surface.area (C.point '' intrinsicInterior C.model):=(pieceAt_region B hc l kappa hi hs hd beta c).area_image.symm
      _=B.surface.area (Q.point '' intrinsicInterior Q.model):=congrArg B.surface.area (hY.symm.trans hQ.symm)
      _=Q.model.surface.area univ:=QD.area_image
      _≤_:=hA
  have hCap:=(JointTopology.topology_bounds_of_physical_area C.model A hArea).2.1
  have hg:=pieceAt_genus B hc l kappa hi hs hd beta c
  have hb:=sourceBoundaryCount B hc l kappa hi hs hd beta c
  rw [←hg,hb]
  simpa only [C,add_assoc] using hCap

/-- The normalized full catalogue has the true original perimeter witness's
length budget, without assuming equality of formal perimeter representations. -/
theorem normalized_catalogue_length_of_physical_budget (SP : SupportingPieceClassics B hc)
    (A W : ℝ) (Y : PhysicalBoundedCarrier B hc SP A W) :
    (∑gamma∈boundaryCatalogue B (normalizedPiece B hc l SP Y.val),B.curves.length gamma)≤W:=by
  obtain ⟨Q,QD,QB,hY,_hA,hW⟩:=Y.property
  rw [normalized_catalogue B hc l SP Y.val Q QD QB hY]
  exact (boundaryCatalogue_length_le B Q).trans hW

/-- Original two-carrier union-cut length budget, with equal seam curves
deduplicated. Every formal side is still retained by the actual cut. -/
theorem pair_union_length_of_physical_budgets (P Q : SupportingPieceClassics B hc)
    (A1 A2 W1 W2 : ℝ) (Y : PhysicalBoundedCarrier B hc P A1 W1)
    (Z : PhysicalBoundedCarrier B hc Q A2 W2) :
    (∑gamma∈boundaryCatalogue B (normalizedPiece B hc l P Y.val)∪
      boundaryCatalogue B (normalizedPiece B hc l Q Z.val),B.curves.length gamma)≤W1+W2:=by
  let F:=boundaryCatalogue B (normalizedPiece B hc l P Y.val)
  let K:=boundaryCatalogue B (normalizedPiece B hc l Q Z.val)
  have he:=Finset.sum_union_inter (s₁:=F) (s₂:=K) (f:=fun gamma=>B.curves.length gamma)
  have hnon : 0≤∑gamma∈F∩K,B.curves.length gamma:=
    Finset.sum_nonneg (fun gamma _=>(B.curves.representative gamma).period_pos.le)
  exact (show (∑gamma∈F∪K,B.curves.length gamma)≤
    (∑gamma∈F,B.curves.length gamma)+(∑gamma∈K,B.curves.length gamma) by linarith).trans
      (add_le_add (normalized_catalogue_length_of_physical_budget B hc l P A1 W1 Y)
        (normalized_catalogue_length_of_physical_budget B hc l Q A2 W2 Z))

end WP.V5.Stage1.DisjointCarriers
