import Papers.WP.Proof.Local.ActualOverlapCover.Data

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 6000000
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set Metric
open scoped UpperHalfPlane MatrixGroups Classical Pointwise ENNReal
namespace WP.V5.Stage1.OverlapCover
open WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortSupportingPieceGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.Representation WP.V5.Local.SupportConjugation
open WP.V5.Local.FixedTuple WP.V5.Local.CosetUnfolding
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.BoundedCarrierCount
open WP.V5.CarrierRootedCut WP.V5.CutFullSupport WP.V5.BoundedCodes
open WP.Geometry.HyperbolicCusps
variable (B : BorderedGeometry.{u,v}) (hc : B.surface.domain=univ) (h : DeckRegularity B.surface)
  (l : SL2Lift (sourceDeck B.surface)) {n : ℕ} (beta : Fin n≃ParabolicCuspClass l.group)
  (SP : SupportingPieceClassics B hc)

/-- Every original physical overlap/window pair has a genuine same-carrier
TWO-coset/record-tuple code. All root/group/window prerequisites are supplied
by the actual geometric and normalization producers, not assumed as data. -/
theorem original_overlap_pair_has_active_code (R : ℝ) (j : ℕ) (hj : 1≤j) (z w : PSL2)
    (p : SourcePair B hc h SP R j z w) :
    ∃c : PairCode B hc h l beta SP R j,
      codeTuplePair B hc h l beta SP c=
        ((fun i=>(p.val.1.val i : PSL2)),(fun i=>(p.val.2.val i : PSL2))) ∧
      codeActive B hc h l beta SP z w c :=by
  obtain ⟨D,E,s,t,hOver⟩:=p.property.1
  have hA (i : Fin j) : dist (z•UpperHalfPlane.I)
      ((p.val.1.val i : PSL2)•(z•UpperHalfPlane.I))≤R:=by
    have hh:=p.property.2.1 i
    change displacement (z⁻¹*(p.val.1.val i : PSL2)*z)≤R at hh
    rwa [←FunnelConfinement.displacement_frame_basepoint] at hh
  have hB (i : Fin j) : dist (w•UpperHalfPlane.I)
      ((p.val.2.val i : PSL2)•(w•UpperHalfPlane.I))≤R:=by
    have hh:=p.property.2.2 i
    change displacement (w⁻¹*(p.val.2.val i : PSL2)*w)≤R at hh
    rwa [←FunnelConfinement.displacement_frame_basepoint] at hh
  obtain ⟨Y,d,e,hd,he⟩:=original_overlapping_tuples_enter_bounded_record B hc h l beta hj
    p.val.1 p.val.2 D E SP SP SP s t hOver (z•UpperHalfPlane.I) (w•UpperHalfPlane.I) R hA hB
  obtain ⟨q,u,_hu,hRecA,hRootA,hWinA⟩:=actual_record_literal_coset_tuple_of_transport B hc h l beta SP Y.val
    p.val.1 (z•UpperHalfPlane.I) R (R/2) d hA hd.2.2.1 hd.2.1
  obtain ⟨r,v,_hv,hRecB,hRootB,hWinB⟩:=actual_record_literal_coset_tuple_of_transport B hc h l beta SP Y.val
    p.val.2 (w•UpperHalfPlane.I) R (R/2) e hB he.2.2.1 he.2.1
  let q0:=carrierRecord B hc l beta SP Y.val
  let K:=(starGroup B hc l beta h q0).val
  have huWin : ((q.out : PSL2)⁻¹*z)∈windowFrames K R j u:=by
    intro i
    change displacement (((q.out : PSL2)⁻¹*z)⁻¹*(u.val i : PSL2)*((q.out : PSL2)⁻¹*z))≤R
    rw [←FunnelConfinement.displacement_frame_basepoint]
    simpa only [mul_smul] using hWinA i
  have hvWin : ((r.out : PSL2)⁻¹*w)∈windowFrames K R j v:=by
    intro i
    change displacement (((r.out : PSL2)⁻¹*w)⁻¹*(v.val i : PSL2)*((r.out : PSL2)⁻¹*w))≤R
    rw [←FunnelConfinement.displacement_frame_basepoint]
    simpa only [mul_smul] using hWinB i
  let c : PairCode B hc h l beta SP R j:=⟨Y,q,r,u,v⟩
  refine ⟨c,?_,huWin,hvWin,hRootA,hRootB⟩
  apply Prod.ext
  · funext i
    exact (hRecA i).symm
  · funext i
    exact (hRecB i).symm

end WP.V5.Stage1.OverlapCover
