import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalReverseFixed

/-! Each active external wall is flanked by both primitive returns and gives the exterior gap. -/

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
theorem left_active (j : awake hG o ho i) (hj : ¬ incoming hG i j.val)
    {y : ℝ} (hy : period o ho j.val G y)
    {P : SL(2, ℝ)} (hl : same (link o ho i j.val) P) (hp : aligned P)
    (hA : neighbors (peripheral P y) x) :
    ∃ k, coversAt hG o ho i x (opposite (peripheral P y) x) k := by
  let A := peripheral P y
  obtain ⟨g, _, he, he'⟩ := frame_period hG o ho i hl hy
  have hi := awake.ne hG o ho i j
  have hn : i ≠ move hG g i :=
    (root_free hG o ho j.val hb he' (neg_ne_zero.mpr hy.1.ne') i hi.symm).symm
  obtain ⟨v, hv', hv₀⟩ := opposite_word hG o ho i hx he
  have hn' : i ≠ move hG v i := by
    rw [hv']
    exact inverse_target hG g i i hn.symm
  have hu : gap hG o ho i j = Ioo (farTip A) (leftTip A) :=
    (only_shadow hG o ho i hc hv hb j hj).trans (link_shadow o ho i hl hp hy.1)
  obtain ⟨k, M, hM, hd, hm, ht⟩ := enclosure hG o ho i hc hv hb hx j hj hn' hv₀
    (opposite_neighbors hA)
  have h₀ : farTip A < leftTip A := nonempty_Ioo.mp (hu ▸ gap_nonempty hG o ho i j)
  have h₁ := tips_lt (opposite_neighbors hA)
  rw [opposite_tip hA] at h₁ ht
  have h₂ : rightTip M x = farTip (peripheral P y) := by
    rw [hu, Ioo_disjoint_Ioo, max_eq_left (hm.trans h₁.le), min_le_iff] at hd
    exact le_antisymm (hd.resolve_left h₀.not_ge) ht
  obtain ⟨u, _, hu'⟩ := hM.2.1
  obtain ⟨z, hz, e⟩ := powered_at_right hG o ho i hb hx hy hl hp hu' hM.1 h₂
  have hh := no_hidden_power hp hy.1 hA (e ▸ origin_neighbors hM.1) hz (by
    rw [← e, ← opposite_width hA, ← opposite_width (origin_neighbors hM.1),
      opposite_origin, opposite_tip hA]
    exact sub_le_sub ht hm)
  have heq : M = opposite (peripheral P y) x := by
    rw [hh, ← e, opposite_origin]
  exact ⟨k, heq ▸ hM⟩

open WP.Geometry.HyperbolicModel.Axial.Classification WP.V5.GenuineChildCut
open scoped ENNReal

include hc hv hb hx in
theorem triplet (j : awake hG o ho i) (hj : ¬ incoming hG i j.val)
    {y : ℝ} (hy : period o ho j.val G y) :
    ∃ P : SL(2, ℝ), same (link o ho i j.val) P ∧ aligned P ∧
    ∃ r l : awake hG o ho i, coversAt hG o ho i x (peripheral P y) r ∧
      coversAt hG o ho i x (opposite (peripheral P y) x) l ∧
      volume (gap hG o ho i j) + volume (gap hG o ho i r) + volume (gap hG o ho i l) =
        ENNReal.ofReal (fourMarkedBoundaryGap x y (traceLength (slide (peripheral P y) (-x)))) := by
  obtain ⟨P, hl, hp⟩ := link_exists hG o ho i hc hv hb hx hy (awake.ne hG o ho i j)
  obtain ⟨r, hr⟩ := right_active hG o ho i hc hv hb hx j hj hy hl hp
  obtain ⟨l, hl'⟩ := left_active hG o ho i hc hv hb hx j hj hy hl hp hr.1
  refine ⟨P, hl, hp, r, l, hr, hl', ?_⟩
  rw [only_shadow hG o ho i hc hv hb j hj, link_shadow o ho i hl hp hy.1,
    hr.2.2, hl'.2.2, Real.volume_Ioo, Real.volume_Ioo, Real.volume_Ioo, opposite_width hr.1,
    add_assoc, ← two_mul]
  have h := outer_volume hr.1
  rw [peripheral_length P hy.1, visible_interval hr.1, Real.volume_Ioo, Real.volume_Ioo] at h
  exact h

end WP.Geometry.HyperbolicGaps.Normal
