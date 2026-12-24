import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Pool
import Papers.WP.Proof.Critical.TrueCutRecording.Finite
import Papers.WP.Proof.Local.JointCarrierTopology.Proper

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set
open scoped UpperHalfPlane MatrixGroups Classical
namespace WP.V5.Stage1.BadCarrierRecord
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

/-- The actual area budget and ordinary ambient genus make the original
bad support proper with positive boundary. Its SAME true finite pool is
therefore nonempty, without an assumed positive record size or count bound. -/
theorem actual_bad_piece_true_pool_positive
    (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(l:SL2Lift (sourceDeck B.surface))
    {n:ℕ}(beta:Fin n≃ParabolicCuspClass l.group)
    (Q:IntrinsicPiece B)(QD:IntrinsicRegionData B Q)(QB:IntrinsicBoundaryData B Q)
    (hne:(Q.point '' intrinsicInterior Q.model).Nonempty)
    (hGt:ENNReal.ofReal (2*Real.pi)<Q.model.surface.area univ)
    (A W:ℝ)(hA:Q.model.surface.area univ≤ENNReal.ofReal A)(hW:boundaryLength Q.boundary≤W)
    (g:ℕ)(hg:B.genus=g)(hclosed:B.boundaries=0)
    (hlarge:WP.V5.Stage1.JointTopology.eulerCap A+2<g) :
    let _:=WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
    let _:=WP.V5.Stage1.CoherentLift.source_lift_free B.surface l
    (1:ENNReal)≤poolCount B hc l beta W (WP.V5.Stage1.JointTopology.eulerCap A:ℝ)
      (WP.V5.Stage1.JointTopology.eulerCap A+2) := by
  dsimp only
  let _:=WP.V5.Stage1.CoherentLift.source_lift_discrete B.surface l
  let _:=WP.V5.Stage1.CoherentLift.source_lift_free B.surface l
  obtain ⟨_hProper,hb,_hType⟩:=WP.V5.Stage1.JointTopology.piece_large_genus_from_area B hc Q QD hne A hA
    g hg hclosed hlarge
  obtain ⟨r,s,c,_hImage,_hMass⟩:=exists_true_bad_pool_record B hc l beta Q QD QB hne hb hGt A W hA hW
  let q:Pool B hc l beta (WP.V5.Stage1.JointTopology.eulerCap A+2) W
      (WP.V5.Stage1.JointTopology.eulerCap A:ℝ):=⟨r,s,c⟩
  have hcard:1≤Fintype.card (Pool B hc l beta (WP.V5.Stage1.JointTopology.eulerCap A+2) W
      (WP.V5.Stage1.JointTopology.eulerCap A:ℝ)):=by
    have :Nonempty (Pool B hc l beta (WP.V5.Stage1.JointTopology.eulerCap A+2) W
        (WP.V5.Stage1.JointTopology.eulerCap A:ℝ)):=⟨q⟩
    exact Fintype.card_pos_iff.mpr this
  unfold poolCount
  exact_mod_cast hcard

end WP.V5.Stage1.BadCarrierRecord
