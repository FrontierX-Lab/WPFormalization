import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalTile

/-! Shared returning walls force two-generator pants monodromy. -/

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
theorem tile_generates (j k r l : awake hG o ho i)
    (hj₀ : ¬ incoming hG i j.val) (hk₀ : ¬ incoming hG i k.val)
    {p q b c : ℝ} (hj : gap hG o ho i j = Ioo p q) (hr : gap hG o ho i r = Ioo q b)
    (hk : gap hG o ho i k = Ioo b c) (hl : gap hG o ho i l = Ioo c (p + x))
    {u : G} (hu : same (matrix o ho i u) (diagonal x)) {H : Subgroup G} (hu' : u ∈ H)
    {v w : G} (hv' : v ∈ H) (hw' : w ∈ H)
    (hr' : move hG v i = r.val) (hl' : move hG w i = l.val) : H = ⊤ := by
  have hf (g : G) (hg : move hG g i = i) : g ∈ H := by
    obtain ⟨a, rfl⟩ := fix_power hG o ho i hx hu g hg
    exact H.zpow_mem hu' a
  refine generate hG o ho i hc hv hb hx H hf ?_
  rintro g ⟨s, hs⟩
  obtain ⟨m, hm, _⟩ := existsUnique_add_zsmul_mem_Ico hx.1 s p
  rw [zsmul_eq_mul] at hm
  obtain ⟨t, ht, ht'⟩ := shift_fix hG o ho i hx m
  have hh := shift_first hG o ho i ht' ht _ _ hs
  rw [← move_mul] at hh
  let a : awake hG o ho i := ⟨_, _, hh⟩
  have htg : t * g ∈ H := by
    have he (z : awake hG o ho i) (h : a = z) : move hG (t * g) i = z.val :=
      congrArg Subtype.val h
    have he' : s + m * x ∈ gap hG o ho i a := ⟨hh.choose, hh.choose_spec.1⟩
    rcases four_tiles hG o ho i hc hv hb hx j k r l hj hr hk hl hm a he' with h|h|h|h
    · exact False.elim (hj₀ ⟨_, he j h⟩)
    · exact same_move_mem hG o ho i hx hu hu' hv' ((he r h).trans hr'.symm)
    · exact False.elim (hk₀ ⟨_, he k h⟩)
    exact same_move_mem hG o ho i hx hu hu' hw' ((he l h).trans hl'.symm)
  exact inv_mul_cancel_left t g ▸ H.mul_mem (H.inv_mem (hf t ht)) htg

include hc hv hb hx in
theorem cycle_generates (j k r l : awake hG o ho i)
    (hj₀ : ¬ incoming hG i j.val) (hk₀ : ¬ incoming hG i k.val)
    {A B : SL(2, ℝ)} (hj : gap hG o ho i j = Ioo (farTip A) (leftTip A))
    (hk : gap hG o ho i k = Ioo (farTip B) (leftTip B))
    (hr : coversAt hG o ho i x A r) (hr' : coversAt hG o ho i x (opposite B x) r)
    (hl : coversAt hG o ho i x B l) {u v w : G}
    (hu : same (matrix o ho i u) (diagonal x))
    (hv' : same (matrix o ho i v) A)
    (hw' : same (matrix o ho i w) B) :
    v = w⁻¹ * u ∧ Subgroup.closure ({u, w} : Set G) = ⊤ := by
  obtain rfl := (covers_unique hG o ho i hx hr hr').symm
  have ev : v = w⁻¹ * u := by
    apply element_of_same o ho i
    rw [matrix_mul, ← matrix_inv]
    exact hv'.trans (hw'.backed.mul hu).symm
  have rt := hr.2.2
  have lt := hl.2.2
  rw [opposite_tip hl.1] at rt
  rw [show rightTip B x = farTip (opposite B x) + x by rw [opposite_far hl.1, sub_add_cancel]]
    at lt
  let H := Subgroup.closure ({u, w} : Set G)
  have huH : u ∈ H := Subgroup.subset_closure (by simp)
  have hwH : w ∈ H := Subgroup.subset_closure (by simp)
  have hvH : v ∈ H := ev.symm ▸ H.mul_mem (H.inv_mem hwH) huH
  refine ⟨ev, tile_generates hG o ho i hc hv hb hx j k r l hj₀ hk₀ hj rt hk lt
    hu huH hvH hwH ?_ ?_⟩
  · obtain ⟨a, ha, ea⟩ := hr.2.1
    rwa [element_of_same o ho i (hv'.trans ea.symm)]
  obtain ⟨a, ha, ea⟩ := hl.2.1
  rwa [element_of_same o ho i (hw'.trans ea.symm)]

end WP.Geometry.HyperbolicGaps.Normal
