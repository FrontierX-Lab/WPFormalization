import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOrderRuns

/-! Sign tests independent of all orientations used to choose wall generators. -/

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


variable [DiscreteTopology G] (hc : IsClosed U)
    (hv : GeodesicallyConvex U) (hb : LocallyGeodesicBoundary U)
    {a : G} (ha : Runs o ho i a)


include hG hc hv hb ha in
theorem orientation : ∃ direction : Prop, ∀ {j k : BoundaryWall U}, i ≠ j → i ≠ k →
    j ≠ k → ∀ {b c : G}, Runs o ho j b → Runs o ho k c →
    (0 < triple a.val b.val c.val ↔ (beforeWall o ho i j k ↔ direction)) := by
  obtain ⟨x,hx,h|h⟩ := ha
  · refine ⟨True,?_⟩
    intro j k hj hk hne b c hb' hc'
    rw [iff_true]
    exact run_pos hG o ho i hc hv hb hj hk hne hx h hb' hc'
  refine ⟨False,?_⟩
  intro j k hj hk hne b c hb' hc'
  rw [iff_false, ← before_flip o ho i hc hv hb hj hk hne]
  have h' : same (matrix o ho i a⁻¹) (diagonal x) := by
    rw [← matrix_inv]
    simpa only [diagonal_inv,neg_neg] using h.inv
  have he := run_pos hG o ho i hc hv hb hk hj hne.symm hx h' hc' hb'
  rwa [Subgroup.coe_inv, first_inv, swap, neg_neg] at he

include hG hc hv hb ha in
theorem run_ne_zero {j k : BoundaryWall U} (hj : i ≠ j) (hk : i ≠ k) (hne : j ≠ k)
    {b c : G} (hb' : Runs o ho j b) (hc' : Runs o ho k c) :
    triple a.val b.val c.val ≠ 0 := by
  obtain ⟨D,h⟩ := orientation hG o ho i hc hv hb ha
  have hp := h hj hk hne hb' hc'
  have hn := h hk hj hne.symm hc' hb'
  rw [swap, before_flip o ho i hc hv hb hj hk hne] at hn
  intro he
  rw [he, lt_self_iff_false] at hp
  rw [he, neg_zero, lt_self_iff_false] at hn
  tauto

include hG hc hv hb ha in
theorem sign_test {j k l : BoundaryWall U} (hj : i ≠ j) (hk : i ≠ k) (hl : i ≠ l)
    (hj' : j ≠ k) (hl' : l ≠ k) {b c d : G}
    (hb' : Runs o ho j b) (hc' : Runs o ho k c) (hd' : Runs o ho l d) :
    (beforeWall o ho i j k ↔ beforeWall o ho i l k) ↔
      (0 < triple a.val b.val c.val ↔ 0 < triple a.val d.val c.val) := by
  obtain ⟨D,h⟩ := orientation hG o ho i hc hv hb ha
  rw [h hj hk hj' hb' hc', h hl hk hl' hd' hc']
  by_cases hD : D <;> simp only [hD, iff_true, iff_false, not_iff_not]

end OrderTrace

end WP.Geometry.HyperbolicGaps.Normal
