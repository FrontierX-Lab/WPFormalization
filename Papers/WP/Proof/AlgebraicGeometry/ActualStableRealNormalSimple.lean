import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCleanContact

/-! Active gaps correspond exactly to projected simple normal segments. -/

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


def simpleNormal (j : BoundaryWall U) : Prop :=
  i ≠ j ∧ ∃ s T, 0 ≤ T ∧ ray o ho i s T ∈ j.val ∧
    ∀ (g : G) (u v : ℝ), 0 ≤ u → u < v → v ≤ T → g • ray o ho i s u ≠ ray o ho i s v

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)

include hx in
omit [DiscreteTopology G] in
theorem stabilizer_no_return (g : G) (hg : move hG g i = i) (s u v : ℝ) (hu : u < v) :
    g • ray o ho i s u ≠ ray o ho i s v := by
  obtain ⟨_,he⟩ := fix_shift hG o ho i hx g hg
  rw [ray_shift o ho i he,ray,ray]
  intro e
  have hh := (MulAction.injective _).eq_iff.mp e
  exact hu.ne (congrArg Prod.fst (fermiChart.symm.injective
    (show fermiChart.symm (u,_) = fermiChart.symm (v,_) from hh)))

include hc hv hb hx in
theorem simple_of_active {j : BoundaryWall U} (h : active (event hG o ho i) j) :
    simpleNormal (G := G) o ho i j := by
  obtain ⟨s,⟨T,he,hmin⟩,hs⟩ := clean_contact hG o ho i hc hv hb hx h
  obtain ⟨hi,hT,hj|⟨g,hg,u,hu,ht,he⟩⟩ := he
  · refine ⟨hi,s,T,hT,hj,?_⟩
    intro g u v hu huv hvT hgu
    by_cases hg : move hG g i = i
    · exact stabilizer_no_return hG o ho i hx g hg s u v huv hgu
    by_cases hn : move hG g i = j
    · exact hs g hn ⟨u,v,hu,huv,(matrix_ray o ho i g s u v).mp hgu⟩
    have hc' : event hG o ho i (move hG g i) s v :=
      ⟨Ne.symm hg, hu.trans huv.le, Or.inr ⟨g,rfl,u,hu,huv,hgu⟩⟩
    obtain rfl := le_antisymm hvT (hmin _ _ hc')
    obtain ⟨k, t, hk, ht⟩ := event_wall hG o ho i hb s v _ _ hc' hj hn
    exact ht.not_ge (hmin k t hk)
  exact (hs g hg ⟨u,T,hu,ht,(matrix_ray o ho i g s u T).mp he⟩).elim

include hc hv hb in
omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem active_of_simple {j : BoundaryWall U} (h : simpleNormal (G := G) o ho i j) :
    active (event hG o ho i) j := by
  obtain ⟨hi,s,T,hT,hj,hs⟩ := h
  refine ⟨s,T,⟨hi,hT,Or.inl hj⟩,?_⟩
  rintro k v ⟨hk,hv',h|⟨g,_,u,hu,huv,e⟩⟩
  · by_contra! ht
    have he := passes _ s v T (path_starts o ho i k hc hv hb hk s)
      ((path_zero_iff o ho i k s v).mp h) hv' ht
    rw [mul_smul] at he
    exact he.not_ge (wall_inside_nonneg U hv o ho k _ (hc.frontier_subset
      (j.property.choose_spec.2 hj)))
  exact le_of_not_gt fun ht => hs g u v hu huv ht.le e

include hc hv hb hx in
theorem active_iff_simple (j : BoundaryWall U) :
    active (event hG o ho i) j ↔ simpleNormal (G := G) o ho i j :=
  ⟨simple_of_active hG o ho i hc hv hb hx, active_of_simple hG o ho i hc hv hb⟩

end WP.Geometry.HyperbolicGaps.Normal
