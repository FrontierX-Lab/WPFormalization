import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortCross

/-! Short returns are active, since all translates avoid crossing. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

namespace WP.Geometry.HyperbolicGaps.Normal

open Filter Set MeasureTheory Metric
open scoped UpperHalfPlane MatrixGroups _root_.Topology
open WP.V5.Stage1.FermiCollar
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicModel.Axial
open WP.Geometry.HyperbolicCollar
open WP.Geometry.HyperbolicModel.ConvexDomain
variable {G : Subgroup SL(2, ℝ)} {U : Set ℍ} (hG : Invariant G U)
    (o : ℍ) (ho : o ∈ interior U) (i : BoundaryWall U)
open WP.Geometry.HyperbolicModel.Axial.Periods


namespace Short

open OrderTrace
variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)


local notation "m" => matrix o ho i

include hc hv hb hx in
theorem active_short {b : G} (hn : i ≠ move hG b i)
    (hs : size (m b) ^ 2 < 2 * lower x ^ 2) :
    active (event hG o ho i) (move hG b i) := by
  apply (active_iff_uncrossed hG o ho i hc hv hb hx _).mpr
  refine ⟨hn,?_⟩
  intro a ha hc' hab hcb
  rw [← move_mul] at hc' hcb ⊢
  constructor
  · intro h
    by_contra h'
    have h₂ := (before_flip o ho i hc hv hb hc' hn hcb).mpr h'
    exact no_cross hG o ho i hc hv hb hx ha hn hc' hab hcb h h₂ hs (by
      rw [matrix_mul,inv_mul_cancel_left])
  intro h
  by_contra h'
  have h₂ := (before_flip o ho i hc hv hb ha hn hab).mpr h'
  exact no_cross hG o ho i hc hv hb hx hc' hn ha hcb hab h h₂ hs (by
    rw [matrix_mul,mul_inv_rev,inv_mul_cancel_right,size_inverse])

end Short

end WP.Geometry.HyperbolicGaps.Normal
