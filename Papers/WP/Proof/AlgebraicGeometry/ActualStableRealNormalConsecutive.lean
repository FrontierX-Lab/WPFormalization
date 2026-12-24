import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalObstruction

/-! Each end of an active interval has at most one immediately adjacent active interval. -/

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

def follows (j k : awake hG o ho i) : Prop :=
  ∃ a b c : ℝ, gap hG o ho i j = Ioo a b ∧ gap hG o ho i k = Ioo b c

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem gap_ends {j : awake hG o ho i} {a b c d : ℝ}
    (h : gap hG o ho i j = Ioo a b) (e : gap hG o ho i j = Ioo c d) : a = c ∧ b = d := by
  have hn := gap_nonempty hG o ho i j
  have hl := (Ioo_subset_Ioo_iff (nonempty_Ioo.mp (h ▸ hn))).mp (h.symm.trans e).subset
  have hr := (Ioo_subset_Ioo_iff (nonempty_Ioo.mp (e ▸ hn))).mp (e.symm.trans h).subset
  exact ⟨le_antisymm hr.1 hl.1, le_antisymm hl.2 hr.2⟩

include hc hv hb hx in
theorem unique_after {j k l : awake hG o ho i}
    (h : follows hG o ho i j k) (e : follows hG o ho i j l) : k = l := by
  obtain ⟨a, b, c, hj, hk⟩ := h
  obtain ⟨d, f, g, hj', hl⟩ := e
  obtain rfl := (gap_ends hG o ho i hj hj').2
  have hc' := nonempty_Ioo.mp (hk ▸ gap_nonempty hG o ho i k)
  have hg' := nonempty_Ioo.mp (hl ▸ gap_nonempty hG o ho i l)
  apply (gap_disjoint hG o ho i hc hv hb hx).eq
  rw [hk, hl, Ioo_disjoint_Ioo, max_self, not_le]
  exact lt_min hc' hg'

include hc hv hb hx in
theorem unique_before {j k l : awake hG o ho i}
    (h : follows hG o ho i k j) (e : follows hG o ho i l j) : k = l := by
  obtain ⟨a, b, c, hk, hj⟩ := h
  obtain ⟨d, f, g, hl, hj'⟩ := e
  obtain rfl := (gap_ends hG o ho i hj hj').1
  have ha' := nonempty_Ioo.mp (hk ▸ gap_nonempty hG o ho i k)
  have hd' := nonempty_Ioo.mp (hl ▸ gap_nonempty hG o ho i l)
  apply (gap_disjoint hG o ho i hc hv hb hx).eq
  rw [hk, hl, Ioo_disjoint_Ioo, min_self, not_le]
  exact max_lt ha' hd'

end WP.Geometry.HyperbolicGaps.Normal
