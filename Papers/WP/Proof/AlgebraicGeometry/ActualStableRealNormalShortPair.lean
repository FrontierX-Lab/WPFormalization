import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalShortMoves

/-! Equal small adjacent traces yield an active return with positive switch. -/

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

local notation "m" => matrix o ho i
variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)


include hc hv hb hx in
theorem short_pair {a b : G} (ha : same (m a) (diagonal (-x)))
    (he : |tau (m b)| = |tau (m (b * a))|) (ht : |tau (m b)| ^ 2 < 5) :
    active (event hG o ho i) (move hG b i) ∧ 0 < turn a.val b.val := by
  have hn := must_move hG o ho i hx ha he
  obtain ⟨A,hA,h⟩ := matrix_aligned hG o ho i hc hv hb hx b hn
  have hu := matrix_trace o ho i b
  rw [same_abs hA] at ht hu
  rw [matrix_mul,same_abs hA,same_abs (hA.mul ha),← slide] at he
  have hm := tau_slide_strict h (show -x < 0 from neg_neg_of_pos hx.1)
  simp only [slide_zero] at hm
  have hof := (abs_eq_abs.mp he).resolve_left hm.ne.symm
  have hp : 0 < tau A := by linarith
  rw [abs_of_pos hp] at hu
  have hne : neighbors A x := ⟨h,hx.1,hu,by linarith⟩
  constructor
  · apply active_short hG o ho i hc hv hb hx hn
    rw [size_same hA]
    exact size_sq hne hof (by rwa [sq_abs] at ht)
  rw [turn_frame o ho i,turn_same ha hA]
  exact turn_pos hne

end Short

end WP.Geometry.HyperbolicGaps.Normal
