import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCornerRibbon

/-! Each active adjacent return gives two disjoint marked simple loop representatives. -/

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



variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)
local notation "π" => WP.Geometry.HyperbolicModel.OrbitSurface.projection G
local notation "P" => wallFrame U o ho i
local notation "R" => ray o ho i

open WP.Critical.ShortConfiguration WP.External.ShortRegularNeighborhoodGeometry
open WP.V5.Stage1.GeodesicNeighborhood WP.V5.Stage1.LeafNeighborhood
open WP.External.ShortLoopStraighteningGeometry
open WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Leading.Fixed.Trinion.Walk
open scoped unitInterval

open WP.Geometry.HyperbolicModel.Axial.Classification
open WP.Geometry.HyperbolicModel.FiniteCut (actual_reversed_axis_frame_negative_side_iff)

include hc hv hb hx in
theorem balanced_return {a b : G} {A : SL(2, ℝ)}
    (ha : same (matrix o ho i a) (diagonal (-x)))
    (hb' : same (matrix o ho i b) A) (hA : neighbors A x)
    (he : active (event hG o ho i) (move hG b i)) :
    ∃ (u : Loop G b) (v : Loop G (b * a)), Disjoint u.trace v.trace := by
  obtain ⟨s,hs⟩ := exists_balanced hA.signs
  have hn := awake.ne hG o ho i ⟨_,he⟩
  have hmem := (direct_shadow hG o ho i hc hv b hb' hA.signs s).mpr (hs.direct_ray hA.signs)
  obtain ⟨T,hT,hj⟩ := (wall_region o ho i (move hG b i) hc hv hb hn s).mpr hmem
  have hpos : 0 < T := by
    refine lt_of_le_of_ne hT ?_
    intro ht
    subst T
    exact Set.disjoint_left.mp (boundaryWall_disjoint U hb _ _ hn) (ray_begin o ho i s) hj
  have hU : R s T ∈ U := hc.frontier_subset ((move hG b i).property.choose_spec.2 hj)
  obtain ⟨t,ht,ht',h₁⟩ := balanced.arrival hG o ho i hs hA hb' hj
  let u := backCuff o ho i s
  have h0 : R s 0 = u 0 := by simp [u,backCuff]
  have hinj := central_arc hG o ho i hc hv hb hx he hT hj
    (fun k hk => shared_target hG o ho i hx hb' hs hk)
  have hAvoid (r : ℝ) (hr : r ∈ Ioo 0 T) : π (R s r) ∉ range (π ∘ u) := by
    rintro ⟨p,hp⟩
    obtain ⟨g,hg⟩ := (OrbitSurface.projection_eq_iff G _ _).mp hp
    exact avoids_walls o ho i hc hv hb hU hr (move hG g i)
      ⟨_,ray_begin o ho i (s-p),hg⟩
  apply ribbon_pair u (R s) (back_isometry o ho i s) (ray_isometry o ho i s) x t T
    ht ht' hpos b a h0 h₁ (back_shift o ho i ha s) (back_injective hG o ho i hb hx s)
    hinj hAvoid (P * quarterTurn) (((b : SL(2, ℝ)) * P) * quarterTurn) (-s)
    (back_frame o ho i s)
  · intro r
    rw [show u r = _ from back_frame o ho i s r,conjugateAxis,conjugateAxis,
      mul_assoc,mul_smul,mul_smul,mul_smul]
    rfl
  · intro r hr
    exact (actual_reversed_axis_frame_negative_side_iff _ _).mpr (starts_inside o ho i s r hr.1)
  intro r hr
  exact (actual_reversed_axis_frame_negative_side_iff _ _).mpr
    (strict_frame hG o ho i hc hv hb hU hr b)

end WP.Geometry.HyperbolicGaps.Normal
