import Papers.WP.Proof.Geometry.ActualFiniteCutOriginalBordered

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 800000
set_option backward.isDefEq.respectTransparency false
open Set Topology
open scoped UpperHalfPlane MatrixGroups
namespace WP.V5.Local.PositiveCoreGenus
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.Geometry.HyperbolicModel.FiniteCut WP.Geometry.HyperbolicModel.ConvexDomain
open WP.Geometry.HyperbolicModel.FiniteCut.CuspPush WP.Geometry.HyperbolicCusps

variable (Delta : Subgroup SL(2,ℝ)) [DiscreteTopology Delta] [IsCancelSMul Delta ℍ]

theorem actual_cusp_necks_closed
    (F : Finset (Classes.Primitive Delta)) (z : ℍ) (hz : z∈cutOpen Delta F)
    (hf : OrbitSurface.area Delta univ≠⊤)
    (hs : ∀ c∈F,InjOn (OrbitSurface.projection Delta ∘ (Classes.representative Delta c).axis)
      (Ico 0 (Classes.length Delta c)))
    (hd : ∀ c∈F,∀d∈F,c≠d→Disjoint (Classes.trace Delta c) (Classes.trace Delta d)) :
    IsClosed (neckSet Delta F z hz hf hs hd) := by
  let := finite_finiteCutCuspClasses Delta F z hz hf
  have he : neckSet Delta F z hz hf hs hd=
      ⋃c : ParabolicCuspClass (pieceGroup Delta F z),
        (fun p : finiteCutCompactCore Delta F z hz=>p.val.val) ⁻¹'
          frontier (cuspClassRegionAt (pieceGroup Delta F z) (finiteCutCoreDepth Delta F z hz) c):=by
    ext p
    simpa only [mem_iUnion,mem_preimage] using neckSet_mem_iff Delta F z hz hf hs hd p
  rw [he]
  exact isClosed_iUnion_of_finite (fun _=>isClosed_frontier.preimage
    (continuous_subtype_val.comp continuous_subtype_val))

end WP.V5.Local.PositiveCoreGenus
