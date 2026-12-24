import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalPowerWidth

/-! A primitive return issuing from the right endpoint of an active exit is itself active. -/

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

def coversAt (x : ℝ) (M : SL(2, ℝ)) (k : awake hG o ho i) : Prop :=
  neighbors M x ∧ (∃ g : G, move hG g i = k.val ∧ same (matrix o ho i g) M) ∧
    gap hG o ho i k = Ioo (leftTip M) (rightTip M x)

include hc hv hb hx in
theorem enclosure (j : awake hG o ho i) (hj : ¬ incoming hG i j.val)
    {g : G} (hn : i ≠ move hG g i) {A : SL(2, ℝ)}
    (ha : same (matrix o ho i g) A) (hA : neighbors A x) :
    ∃ (k : awake hG o ho i) (M : SL(2, ℝ)), coversAt hG o ho i x M k ∧
      Disjoint (gap hG o ho i j) (Ioo (leftTip M) (rightTip M x)) ∧
      leftTip M ≤ leftTip A ∧ rightTip A x ≤ rightTip M x := by
  have he : region (event hG o ho i) (move hG g i) =
      Ioo (leftTip A) (rightTip A x) := by
    have h := translated_region hG o ho i hc hv hb hx g hn ha 0
    simp only [Int.cast_zero, zero_mul, slide_zero] at h
    exact h hA
  have ht : (region (event hG o ho i) (move hG g i)).Nonempty := by
    rw [he]
    exact nonempty_Ioo.mpr (tips_lt hA)
  obtain ⟨k, hk, hf⟩ := dominates_return hG o ho i hc hv hb hx hn ⟨g, rfl⟩ ht
  have hd := isolated hG o ho i hc hv hb hx j hj hk
  obtain ⟨f, hl⟩ := hk
  have hi : i ≠ move hG f i := by rw [hl]; exact awake.ne _ _ _ _ k
  obtain ⟨u, M, hu, hm, hM, hh⟩ := return_region hG o ho i hc hv hb hx f hi
  rw [hl, visible_interval hM] at hh
  rw [hl] at hu
  rw [he, gap, hh] at hf
  rw [hh] at hd
  exact ⟨k, M, ⟨hM, ⟨u, hu, hm⟩, hh⟩, hd, (Ioo_subset_Ioo_iff (tips_lt hA)).mp hf⟩

include hc hv hb hx in
theorem right_active (j : awake hG o ho i) (hj : ¬ incoming hG i j.val)
    {y : ℝ} (hy : period o ho j.val G y)
    {P : SL(2, ℝ)} (hl : same (link o ho i j.val) P) (hp : aligned P) :
    ∃ k, coversAt hG o ho i x (peripheral P y) k := by
  let A := peripheral P y
  obtain ⟨g, hg, he, he'⟩ := frame_period hG o ho i hl hy
  have hi := awake.ne hG o ho i j
  have hn : i ≠ move hG g i :=
    (root_free hG o ho j.val hb he' (neg_ne_zero.mpr hy.1.ne') i hi.symm).symm
  have hu : gap hG o ho i j = Ioo (farTip A) (leftTip A) :=
    (only_shadow hG o ho i hc hv hb j hj).trans (link_shadow o ho i hl hp hy.1)
  have hA : neighbors A x := active_contact hG o ho i hc hv hb hx j hj hn he
    (peripheral_aligned hG o ho i hc hv hb hx hy hi hl hp)
    (by rw [peripheral_trace]; linarith [Real.one_le_cosh (y / 2)]) hu
  obtain ⟨k, M, hM, hd, hm, ht⟩ := enclosure hG o ho i hc hv hb hx j hj hn he hA
  have h₀ : farTip A < leftTip A := nonempty_Ioo.mp (hu ▸ gap_nonempty hG o ho i j)
  have h₁ := tips_lt hA
  rw [hu, Ioo_disjoint_Ioo, min_eq_left (h₁.le.trans ht), le_max_iff] at hd
  have h₂ := le_antisymm hm (hd.resolve_left h₀.not_ge)
  obtain ⟨u, _, hu'⟩ := hM.2.1
  obtain ⟨z, hz, e⟩ := powered_at_left hG o ho i hb hy hl hp hu' hM.1 h₂
  have hh := no_hidden_power hp hy.1 hA (e ▸ hM.1) hz (by
    rw [← e]
    exact sub_le_sub ht hm)
  exact ⟨k, by rw [hh, ← e]; exact hM⟩

end WP.Geometry.HyperbolicGaps.Normal
