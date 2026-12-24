import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalFrame

/-! Unique first contact and local persistence on the actual positive-length convex domain. -/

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

theorem regular_event [DiscreteTopology G] [IsCancelSMul G ℍ]
    (hc : IsClosed U) (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U) :
    regular (event hG o ho i) := by
  refine ⟨compact_events hG o ho i hb, ?_, event_separates hG o ho i hb⟩
  rintro j s v ⟨hn, hv', hj | ⟨g, rfl, t, ht, htv, he⟩⟩ T hT
  · exact contact_persists hG o ho i j hc hv hb hn s v hv' hj T hT
  rcases ht.eq_or_lt with h|h
  · subst t
    have hj : ray o ho i s v ∈ (move hG g i).val := ⟨_, ray_begin o ho i s, he⟩
    exact contact_persists hG o ho i _ hc hv hb hn s v hv' hj T hT
  have hτ : tau (matrix o ho i g) ≠ 0 := by
    intro hh
    have h' := matrix_trace o ho i g
    rw [hh, abs_zero] at h'
    norm_num at h'
  have hd := matrix_transverse hG o ho i hc hv hb g hn
  have hp := return_persists _ s t v hτ hd h htv ((matrix_ray o ho i g s t v).mp he) T hT
  filter_upwards [hp] with u hu
  obtain ⟨w, hw, r, hr, hr', he'⟩ := hu
  exact ⟨w, hw, hn, hr.trans hr'.le, Or.inr
    ⟨g, rfl, r, hr, hr', (matrix_ray o ho i g u r w).mpr he'⟩⟩

theorem wall_region_eq (hc : IsClosed U) (hv : GeodesicallyConvex U)
    (hb : LocallyGeodesicBoundary U) (j : BoundaryWall U) (hn : i ≠ j) :
    region (event hG o ho i) j =
      {s | s ∈ shadow o ho i j ∨ ∃ g : G, move hG g i = j ∧ returns (matrix o ho i g) s} := by
  ext s
  constructor
  · rintro ⟨v, _, hv', h | ⟨g, hg, t, ht, htv, he⟩⟩
    · exact Or.inl ((wall_region o ho i j hc hv hb hn s).mp ⟨v, hv', h⟩)
    exact Or.inr ⟨g, hg, t, v, ht, htv, (matrix_ray o ho i g s t v).mp he⟩
  rintro (h | ⟨g, hg, t, v, ht, htv, he⟩)
  · obtain ⟨v, hv', h'⟩ := (wall_region o ho i j hc hv hb hn s).mpr h
    exact ⟨v, hn, hv', Or.inl h'⟩
  exact ⟨v, hn, ht.trans htv.le, Or.inr ⟨g, hg, t, ht, htv, (matrix_ray o ho i g s t v).mpr he⟩⟩

end WP.Geometry.HyperbolicGaps.Normal
