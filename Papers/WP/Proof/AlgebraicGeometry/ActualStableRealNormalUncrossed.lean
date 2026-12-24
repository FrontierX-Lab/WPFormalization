import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallOrder

/-! The exposed normal segments are detected by alternation of four boundary walls. -/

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


def uncrossed (j : BoundaryWall U) : Prop :=
  i ≠ j ∧ ∀ g : G, i ≠ move hG g i → i ≠ move hG g j →
    move hG g i ≠ j → move hG g j ≠ j →
      (beforeWall o ho i (move hG g i) j ↔ beforeWall o ho i (move hG g j) j)

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)

include hc hv hb in
omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem uncrossed_of_test {j : BoundaryWall U} (h : chordTest (G := G) o ho i j) :
    uncrossed hG o ho i j := by
  obtain ⟨hn,s,T,hT,hj,he⟩ := h
  have hs := (wall_region o ho i j hc hv hb hn s).mp ⟨T,hT,hj⟩
  refine ⟨hn,?_⟩
  intro g hi hi' hj' hj''
  have hg : g ≠ 1 := by
    rintro rfl
    apply hi
    apply Subtype.ext
    change i.val = (fun z : ℍ => (1 : SL(2,ℝ)) • z) '' i.val
    simp
  refine (same_side o ho i hc hv hb hi hi' hj' hj'' (z := g • ray o ho i s 0)
    (w := g • ray o ho i s T) ?_ ?_ hs).mpr (he g hg)
  · exact ⟨_,ray_begin o ho i s,rfl⟩
  exact ⟨_,hj,rfl⟩

include hc hv hb hx in
theorem simple_of_uncrossed {j : BoundaryWall U} (h : uncrossed hG o ho i j) :
    simpleNormal (G := G) o ho i j := by
  obtain ⟨hn,he⟩ := h
  obtain ⟨s,hs,hf⟩ := choose_chord hG o ho i hc hv hb hx hn
  obtain ⟨T,hT,hj⟩ := (wall_region o ho i j hc hv hb hn s).mpr hs
  refine ⟨hn,s,T,hT,hj,?_⟩
  intro g u v hu huv hv'
  by_cases hi : i = move hG g i
  · exact stabilizer_no_return hG o ho i hx g hi.symm _ _ _ huv
  by_cases hi' : i = move hG g j
  · have hg : move hG g⁻¹ i = j := by rw [hi',move_inv]
    exact fun h' => hf _ hg v u (by rw [← h', inv_smul_smul])
  by_cases hj' : move hG g i = j
  · exact hf _ hj' _ _
  by_cases hj'' : move hG g j = j
  · intro h'
    have hg := slope_stabilizer hG o ho j g hj'' (ray o ho i s u)
    rw [h'] at hg
    exact (slope_strict o ho i hc hv j hs huv).ne hg
  have hp := (same_side o ho i hc hv hb hi hi' hj' hj''
      (z := g • ray o ho i s 0) (w := g • ray o ho i s T)
      ⟨_,ray_begin o ho i s,rfl⟩ ⟨_,hj,rfl⟩ hs).mp (he g hi hi' hj' hj'')
  exact segment_nocross o ho i s T g hp u v hu (huv.le.trans hv')

include hc hv hb hx in
theorem active_iff_uncrossed (j : BoundaryWall U) :
    active (event hG o ho i) j ↔ uncrossed hG o ho i j :=
  ⟨fun h => uncrossed_of_test hG o ho i hc hv hb
    ((active_iff_chord hG o ho i hc hv hb hx j).mp h), fun h =>
      active_of_simple hG o ho i hc hv hb (simple_of_uncrossed hG o ho i hc hv hb hx h)⟩

end WP.Geometry.HyperbolicGaps.Normal
