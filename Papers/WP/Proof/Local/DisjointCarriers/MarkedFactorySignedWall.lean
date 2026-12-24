import Papers.WP.Proof.Local.DisjointCarriers.PrescribedGraphRawSideCatalog

/-! Every labelled wall of a cut chamber moves by the same original
deck transformation to the canonical chamber of its actual component. -/

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
set_option maxHeartbeats 650000

open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Stage1.DisjointCarriers

open WP.Geometry.HyperbolicModel PrimitiveAxisBridge FiniteCut FiniteCut.MarkedCut
open FiniteCut.GlobalFactory

/-- The entire marked lifted wall and its sign are preserved by the
actual factory transporter used for the chamber and its deck group. -/
theorem factory_signed_wall_transport
    (Δ : Subgroup SL(2, ℝ)) [DiscreteTopology Δ] [IsCancelSMul Δ ℍ]
    (K : Finset (Classes.Primitive Δ)) (z : ℍ) (hz : z ∈ cutOpen Δ K)
    (c : Classes.Primitive Δ) (hc : c ∈ K) (d : Δ)
    (hL : axisLift Δ c d ⊆ frontier (pieceDomain Δ K z)) :
    let v := factoryVertex Δ K z hz
    let w := GlobalFactory.lift Δ K v
    let t := factoryTransporter Δ K z hz
    axisLift Δ c (t * d) = (fun p : ℍ => t • p) '' axisLift Δ c d ∧
      axisLift Δ c (t * d) ⊆ frontier (pieceDomain Δ K w) ∧
      cutLiftSide Δ w c (t * d) = cutLiftSide Δ z c d := by
  intro v w t
  have hU := factoryTransporter_spec Δ K z hz
  have hD : (fun p : ℍ => t • p) '' pieceDomain Δ K z = pieceDomain Δ K w :=
    ((Homeomorph.smul t).image_closure (cutComponent Δ K z)).trans (congrArg closure hU)
  have hF := ((Homeomorph.smul t).image_frontier (pieceDomain Δ K z)).trans (congrArg frontier hD)
  have hAxis := axisLift_translate Δ c d t
  refine ⟨hAxis.symm, hAxis ▸ hF ▸ image_mono hL, ?_⟩
  have htz := hU.subset ⟨z, mem_cutComponent Δ K z hz, rfl⟩
  exact (cutLiftSide_eq_in_chamber Δ K w (lift_mem Δ K v) c hc (t*d) (t • z) htz).trans
    (cutLiftSide_translate Δ z c d t)

end WP.V5.Stage1.DisjointCarriers
