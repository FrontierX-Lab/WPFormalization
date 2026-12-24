import Papers.WP.Proof.Critical.ActualPantsNeighborhoods.Root

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
universe u v
open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups BigOperators Classical
namespace WP.V5.Stage1.BadCarrierRecord
open WP.Critical
open WP.External WP.External.HyperbolicPacking WP.External.ShortFillingGeometry
open WP.External.ShortIntrinsicRegionGeometry WP.External.ShortIntrinsicBoundaryGeometry
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.SupportConjugation WP.V5.CarrierCut WP.V5.CarrierRootedCut
open WP.V5.Stage1.CoherentLift WP.V5.Stage1.OriginalMarkedCut WP.V5.Stage1.TrueCutRecording
open WP.Geometry.HyperbolicModel PrimitiveAxisBridge WP.Geometry.HyperbolicCusps
variable (B:BorderedGeometry.{u,v})(hc:B.surface.domain=univ)(l:SL2Lift (sourceDeck B.surface))
local instance badPoolDiscrete:DiscreteTopology l.group:=source_lift_discrete B.surface l
local instance badPoolFree:IsCancelSMul l.group ℍ:=source_lift_free B.surface l
variable {n:ℕ}(beta:Fin n≃ParabolicCuspClass l.group)

/-- ANY genuine bounded bad support has a positive-size record in the
ORIGINAL actual Window/BadRoot pool. The TRUE descriptor and SAME physical
open component/area are outputs. Repeated boundary shadows are deduplicated
only as edges; all formal root sides remain in the actual descriptor. -/
theorem exists_true_bad_pool_record (Q:IntrinsicPiece B)(QD:IntrinsicRegionData B Q)
    (QB:IntrinsicBoundaryData B Q)(hne:(Q.point '' intrinsicInterior Q.model).Nonempty)
    (hb:0<Q.model.boundaries)(hGt:ENNReal.ofReal (2*Real.pi)<Q.model.surface.area univ)
    (A W:ℝ)(hA:Q.model.surface.area univ≤ENNReal.ofReal A)(hW:boundaryLength Q.boundary≤W) :
    ∃r:PositiveCutSize (WP.V5.Stage1.JointTopology.eulerCap A+2),
      ∃σ:Window B r.val.val W,∃c:BadRoot B hc l beta σ (WP.V5.Stage1.JointTopology.eulerCap A:ℝ),
        Q.point '' intrinsicInterior Q.model=(piece B hc l beta σ c.val).point ''
          intrinsicInterior (piece B hc l beta σ c.val).model ∧
        (piece B hc l beta σ c.val).model.surface.area univ=Q.model.surface.area univ := by
  let F:=boundaryCatalogue B Q
  have hr:0<F.card := by
    apply Finset.card_pos.mpr
    exact ⟨Q.primitiveProjection (Q.boundary.curve ⟨0,hb⟩),
      Finset.mem_image.mpr ⟨⟨0,hb⟩,Finset.mem_univ _,rfl⟩⟩
  have hCard:F.card≤Q.model.boundaries:=by
    exact (Finset.card_image_le).trans_eq (by simp only [Finset.card_univ,Fintype.card_fin])
  have hEuler:=WP.V5.Stage1.JointTopology.negativeEuler_le_of_physical_area Q.model A hA
  have hmodel:=Q.model.euler_eq
  have hCap:F.card≤WP.V5.Stage1.JointTopology.eulerCap A+2:=by omega
  let r:PositiveCutSize (WP.V5.Stage1.JointTopology.eulerCap A+2):=⟨⟨F.card,by omega⟩,hr⟩
  let σ:Window B F.card W:=⟨finiteCatalogCurve B F,by
    refine ⟨?_,?_,?_,?_⟩
    · intro i j he
      exact F.equivFin.symm.injective (Subtype.ext he)
    · intro i
      exact boundaryCatalogue_simple B Q _ (F.equivFin.symm i).property
    · intro i j hij
      have hne:finiteCatalogCurve B F i≠finiteCatalogCurve B F j:=by
        intro he
        exact hij (F.equivFin.symm.injective (Subtype.ext he))
      exact boundaryCatalogue_disjoint B Q QB _ _ (F.equivFin.symm i).property
        (F.equivFin.symm j).property hne
    · intro i
      have hsingle:B.curves.length (finiteCatalogCurve B F i)≤∑g∈F,B.curves.length g:=
        Finset.single_le_sum (fun g _=>(B.curves.representative g).period_pos.le)
          (F.equivFin.symm i).property
      exact hsingle.trans ((boundaryCatalogue_length_le B Q).trans hW)⟩
  obtain ⟨c,hY,hC,hNo⟩:=exists_bad_boundary_root B hc l beta Q QD QB hne hGt A hA
  let a:BadRoot B hc l beta σ (WP.V5.Stage1.JointTopology.eulerCap A:ℝ):=⟨c,hC,hNo⟩
  refine ⟨r,σ,a,hY,?_⟩
  exact (boundary_root_area_euler B hc l beta Q QD QB c hY).1

end WP.V5.Stage1.BadCarrierRecord
