import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalDirect

/-! Each hidden interval lies wholly inside one active gap and avoids all direct exits. -/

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

theorem regular.covers_region {J : Type} {E : J → ℝ → ℝ → Prop} (H : regular E)
    {i : J} (hc : IsPreconnected (region E i)) (hn : (region E i).Nonempty) :
    ∃ j, active E j ∧ region E i ⊆ {s | first E j s} := by
  obtain ⟨s, hs⟩ := hn
  obtain ⟨j, hj⟩ := H.exists_first hs
  refine ⟨j, ⟨s, hj⟩, ?_⟩
  let V := ⋃ k ≠ j, {u | first E k u}
  have hV : IsOpen V := isOpen_iUnion fun k => isOpen_iUnion fun _ => H.isOpen_first k
  refine hc.subset_left_of_subset_union (H.isOpen_first j) hV ?_ ?_ ⟨s, hs, hj⟩
  · apply Set.disjoint_left.mpr
    intro u hu h
    obtain ⟨k, hk, hu'⟩ := mem_iUnion₂.mp h
    exact hk (H.unique hu' hu)
  intro u hu
  obtain ⟨k, hk⟩ := H.exists_first hu
  rcases eq_or_ne k j with rfl|hne
  · exact Or.inl hk
  exact Or.inr (mem_iUnion₂.mpr ⟨k, hne, hk⟩)

def incoming (j : BoundaryWall U) := ∃ g : G, move hG g i = j

variable [DiscreteTopology G] [IsCancelSMul G ℍ] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {x : ℝ} (hx : period o ho i G x)

include hc hv hb hx in
theorem isolated (j : awake hG o ho i) (hj : ¬ incoming hG i j.val)
    {k : BoundaryWall U} (hk : incoming hG i k) :
    Disjoint (gap hG o ho i j) (region (event hG o ho i) k) := by
  apply Set.disjoint_left.mpr
  intro s hs hs'
  rw [gap_eq hG o ho i hc hv hb hx] at hs
  have he := first_direct hG o ho i hc hv hb hs (fun g h => hj ⟨g, h⟩) hs'
  exact hj (he.symm ▸ hk)

include hc hv hb hx in
theorem dominates_return {k : BoundaryWall U} (h : i ≠ k)
    (hk : incoming hG i k) (hn : (region (event hG o ho i) k).Nonempty) :
    ∃ j : awake hG o ho i, incoming hG i j.val ∧
      region (event hG o ho i) k ⊆ gap hG o ho i j := by
  obtain ⟨j, hj, he⟩ := (regular_event hG o ho i hc hv hb).covers_region
    (event_interval hG o ho i hc hv hb hx k h) hn
  have hi : incoming hG i j := by
    by_contra h'
    obtain ⟨s, hs⟩ := hn
    have h₀ := first_direct hG o ho i hc hv hb (he hs) (fun g hh => h' ⟨g, hh⟩) hs
    exact h' (h₀.symm ▸ hk)
  refine ⟨⟨j, hj⟩, hi, ?_⟩
  rw [gap_eq hG o ho i hc hv hb hx]
  exact he

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
include hc hv hb in
theorem only_shadow (j : awake hG o ho i) (hj : ¬ incoming hG i j.val) :
    gap hG o ho i j = shadow o ho i j.val := by
  have hn (g : G) : move hG g i ≠ j.val := fun h => hj ⟨_, h⟩
  rw [gap, wall_region_eq hG o ho i hc hv hb _ (awake.ne hG o ho i j)]
  simp only [hn, false_and, exists_false, or_false, ofPred_mem_eq]

end WP.Geometry.HyperbolicGaps.Normal
