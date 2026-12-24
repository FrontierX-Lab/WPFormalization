import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCycle

/-! Reading a gap from the right at a junction of adjacent intervals. -/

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

include hc hv hb hx in
theorem gap_in_half (j k : awake hG o ho i) {s u v : ℝ}
    (h : gap hG o ho i j = Ioo u v)
    (hs : s ∈ Ico u v) (hk : s ∈ gap hG o ho i k) : k = j := by
  have ht : ∀ᶠ t in 𝓝[>] s, t ∈ gap hG o ho i k :=
    mem_nhdsWithin_of_mem_nhds ((gap_open hG o ho i hc hv hb hx k).mem_nhds hk)
  have hv' : ∀ᶠ t in 𝓝[>] s, t < v :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hs.2)
  have hh : ∀ᶠ t in 𝓝[>] s, s < t := self_mem_nhdsWithin
  obtain ⟨t, ht', hst, htv⟩ := (ht.and (hh.and hv')).exists
  exact (gap_disjoint hG o ho i hc hv hb hx).eq
    (not_disjoint_iff.mpr ⟨t, ht', by rw [h]; exact ⟨hs.1.trans_lt hst, htv⟩⟩)

include hc hv hb hx in
theorem four_tiles (j k r l : awake hG o ho i) {p q b c : ℝ}
    (hj : gap hG o ho i j = Ioo p q) (hr : gap hG o ho i r = Ioo q b)
    (hk : gap hG o ho i k = Ioo b c) (hl : gap hG o ho i l = Ioo c (p + x))
    {s : ℝ} (hs : s ∈ Ico p (p + x)) (a : awake hG o ho i) (ha : s ∈ gap hG o ho i a) :
    a = j ∨ a = r ∨ a = k ∨ a = l := by
  rcases lt_or_ge s q with h|h
  · exact Or.inl (gap_in_half hG o ho i hc hv hb hx j a hj ⟨hs.1, h⟩ ha)
  right
  rcases lt_or_ge s b with h'|h'
  · exact Or.inl (gap_in_half hG o ho i hc hv hb hx r a hr ⟨h, h'⟩ ha)
  right
  rcases lt_or_ge s c with h''|h''
  · exact Or.inl (gap_in_half hG o ho i hc hv hb hx k a hk ⟨h', h''⟩ ha)
  exact Or.inr (gap_in_half hG o ho i hc hv hb hx l a hl ⟨h'', hs.2⟩ ha)

end WP.Geometry.HyperbolicGaps.Normal
