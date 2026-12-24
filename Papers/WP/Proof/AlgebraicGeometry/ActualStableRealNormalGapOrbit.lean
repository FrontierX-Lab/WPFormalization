import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalCovariance

/-! Each full first-contact gap and each integral cuff translate occur in the same family. -/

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

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem gap_nonempty (j : awake hG o ho i) : (gap hG o ho i j).Nonempty := by
  obtain ⟨s, t, ht, _⟩ := j.property
  exact ⟨s, t, ht⟩

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
include hx in
theorem shift_gap (j : awake hG o ho i) (k : ℤ) :
    ∃ l : awake hG o ho i, gap hG o ho i l =
      (fun s : ℝ => s + k * x) '' gap hG o ho i j := by
  obtain ⟨g, hg, he⟩ := shift_fix hG o ho i hx k
  obtain ⟨s, hs⟩ := j.property
  exact ⟨⟨_, s + k * x, shift_first hG o ho i he hg _ _ hs⟩, shift_region hG o ho i he hg _⟩

include hc hv hb hx in
theorem gap_open (j : awake hG o ho i) : IsOpen (gap hG o ho i j) := by
  rw [gap_eq hG o ho i hc hv hb hx j]
  exact (regular_event hG o ho i hc hv hb).isOpen_first _

include hc hv hb hx in
theorem gap_length_le (j : awake hG o ho i) {s t : ℝ}
    (hs : s ∈ gap hG o ho i j) (ht : t ∈ gap hG o ho i j) : t < s + x := by
  obtain ⟨g, hg, he⟩ := shift_fix hG o ho i hx 1
  rw [Int.cast_one, one_mul] at he
  have ht' := event_interval hG o ho i hc hv hb hx j.val (awake.ne hG o ho i j)
  have hi : s + x ∉ gap hG o ho i j := by
    intro h
    rw [gap_eq hG o ho i hc hv hb hx] at hs h
    exact root_free hG o ho i hb he hx.1.ne' j.val (awake.ne hG o ho i j)
      ((regular_event hG o ho i hc hv hb).unique (shift_first hG o ho i he hg _ _ hs) h)
  exact lt_of_not_ge fun h => hi (ht'.ordConnected.out hs ht
    ⟨le_add_of_nonneg_right hx.1.le, h⟩)

include hc hv hb hx in
theorem gap_bdd (j : awake hG o ho i) : BddBelow (gap hG o ho i j) := by
  obtain ⟨t, ht⟩ := gap_nonempty hG o ho i j
  exact ⟨t - x, fun _ hs => sub_le_iff_le_add.mpr (gap_length_le hG o ho i hc hv hb hx j hs ht).le⟩

omit [DiscreteTopology G] [IsCancelSMul G ℍ] in
theorem inf_translate {V : Set ℝ} (h : V.Nonempty) (hb : BddBelow V) (a : ℝ) :
    sInf ((fun s => s + a) '' V) = sInf V + a := by
  have h₀ := h.image (fun s => s + a)
  have h₁ : BddBelow ((fun s => s + a) '' V) := by
    obtain ⟨b, hb'⟩ := hb
    refine ⟨b + a, ?_⟩
    rintro _ ⟨s, hs, rfl⟩
    exact add_le_add_left (hb' hs) _
  apply le_antisymm
  · apply sub_le_iff_le_add.mp
    exact le_csInf h fun s hs => sub_le_iff_le_add.mpr (csInf_le h₁ (mem_image_of_mem _ hs))
  apply le_csInf h₀
  rintro _ ⟨s, hs, rfl⟩
  exact add_le_add_left (csInf_le hb hs) _

end WP.Geometry.HyperbolicGaps.Normal
