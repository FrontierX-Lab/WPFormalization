import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderShadow

/-! Unoriented primitive shifts suffice for testing separation of two walls. -/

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


namespace OrderTrace


def Runs (a : G) : Prop :=
  ∃ x : ℝ, period o ho i G x ∧ (same (matrix o ho i a) (diagonal x) ∨
    same (matrix o ho i a) (diagonal (-x)))

theorem runs_inv {a : G} (ha : Runs o ho i a) : Runs o ho i a⁻¹ := by
  obtain ⟨x,hx,h|h⟩ := ha
  · exact ⟨x,hx,Or.inr (by rw [← matrix_inv, ← diagonal_inv]; exact h.inv)⟩
  refine ⟨x,hx,Or.inl ?_⟩
  rw [← matrix_inv]
  simpa only [diagonal_inv, neg_neg] using h.inv

variable [DiscreteTopology G] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)

include hc hv hb in
theorem before_flip {j k : BoundaryWall U} (hj : i ≠ j) (hk : i ≠ k) (hne : j ≠ k) :
    beforeWall o ho i k j ↔ ¬beforeWall o ho i j k := by
  obtain ⟨s,hs,-⟩ := wall_coordinates o ho i hc hv hb hj (start_mem o ho j 0)
  obtain ⟨t,ht,-⟩ := wall_coordinates o ho i hc hv hb hk (start_mem o ho k 0)
  rw [before_test o ho i hc hv hb hne.symm ht hs,before_test o ho i hc hv hb hne hs ht]
  have h : s ≠ t := by
    rintro rfl
    exact Set.disjoint_left.mp (shadow_disjoint o ho i hc hv hb hne) hs ht
  exact ⟨fun h' => not_lt.mpr h'.le,fun h' => lt_of_le_of_ne (not_lt.mp h') h.symm⟩

include hG hc hv hb in
theorem run_pos {j k : BoundaryWall U} (hj : i ≠ j) (hk : i ≠ k) (hne : j ≠ k)
    {a b c : G} {x : ℝ} (hx : period o ho i G x)
    (ha : same (matrix o ho i a) (diagonal x))
    (hb' : Runs o ho j b) (hc' : Runs o ho k c) :
    0 < triple a.val b.val c.val ↔ beforeWall o ho i j k := by
  obtain ⟨y,hy,hb'⟩ := hb'
  obtain ⟨z,hz,hc'⟩ := hc'
  have he := fun {u v : G} =>
    framed_positive hG o ho i hc hv hb hx hj hk hne hy hz (b := u) (c := v) ha
  rcases hb' with h|h
  · have h' : same (matrix o ho j b⁻¹) (diagonal (-y)) := by
      rw [← matrix_inv, ← diagonal_inv]
      exact h.inv
    rcases hc' with g|g
    · have g' : same (matrix o ho k c⁻¹) (diagonal (-z)) := by
        rw [← matrix_inv, ← diagonal_inv]
        exact g.inv
      simpa only [Subgroup.coe_inv, second_inv, third_inv] using he h' g'
    simpa only [Subgroup.coe_inv, second_inv] using he h' g
  rcases hc' with g|g
  · have g' : same (matrix o ho k c⁻¹) (diagonal (-z)) := by
      rw [← matrix_inv, ← diagonal_inv]
      exact g.inv
    simpa only [Subgroup.coe_inv, third_inv] using he h g'
  exact he h g

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
