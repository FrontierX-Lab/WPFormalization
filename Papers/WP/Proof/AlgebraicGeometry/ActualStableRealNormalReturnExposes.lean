import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalOppositeEndpoint
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealNormalWallPartition

/-! A peripheral endpoint of a visible return exposes the entire neighboring boundary. -/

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

theorem peripheral_interval {P : SL(2, ℝ)} (hP : aligned P) {y : ℝ} (hy : 0 < y) :
    farTip (peripheral P y) < leftTip (peripheral P y) := by
  rw [farTip, leftTip, (peripheral_ratios hP hy).1, (peripheral_ratios hP hy).2]
  apply Real.log_lt_log (div_pos hP.1 hP.2.2.1)
  rw [div_lt_iff₀ hP.2.2.1, div_mul_eq_mul_div, lt_div_iff_of_neg hP.2.2.2]
  have h := P.property
  rw [Matrix.det_fin_two] at h
  linarith

include hc hv hb hx in
theorem return_exposes {j : BoundaryWall U} (hij : i ≠ j)
    {y : ℝ} (hy : period o ho j G y) {P : SL(2, ℝ)}
    (hl : same (link o ho i j) P) (hP : aligned P)
    (r : awake hG o ho i) {b : ℝ}
    (hr : gap hG o ho i r = Ioo (leftTip (peripheral P y)) b) :
    active (event hG o ho i) j ∧ ¬ incoming hG i j := by
  have hs := link_shadow o ho i hl hP hy.1
  have hw := peripheral_interval hP hy.1
  have ht : leftTip (peripheral P y) < b :=
    nonempty_Ioo.mp (hr ▸ gap_nonempty hG o ho i r)
  have hsub : shadow o ho i j ⊆ region (event hG o ho i) j := by
    rw [wall_region_eq hG o ho i hc hv hb _ hij]
    exact fun _ h => Or.inl h
  obtain ⟨s,h₁⟩ := nonempty_Ioo.mpr hw
  have h₂ : s ∈ shadow o ho i j := hs.symm ▸ h₁
  obtain ⟨k,hk,h₃⟩ := (regular_event hG o ho i hc hv hb).covers_region
    (event_interval hG o ho i hc hv hb hx j hij) ⟨s,hsub h₂⟩
  let t : awake hG o ho i := ⟨k,hk⟩
  have h₄ : shadow o ho i j ⊆ gap hG o ho i t := by
    rw [gap_eq hG o ho i hc hv hb hx]
    exact hsub.trans h₃
  have h₅ : ¬ incoming hG i t.val := by
    rintro ⟨g,hg⟩
    have hne : t ≠ r := by
      intro h
      have hm := h₄ h₂
      rw [h,hr] at hm
      exact h₁.2.not_ge hm.1.le
    have hd := gap_disjoint hG o ho i hc hv hb hx hne
    have hi : i ≠ move hG g i := hg.symm ▸ awake.ne _ _ _ _ t
    obtain ⟨u,M,_,hm,hM,he⟩ := return_region hG o ho i hc hv hb hx g hi
    rw [hg,visible_interval hM] at he
    rw [hs, gap,he] at h₄
    obtain ⟨hf,hw'⟩ := (Ioo_subset_Ioo_iff hw).mp h₄
    rw [hr,gap,he,Ioo_disjoint_Ioo,max_eq_right (hf.trans hw.le),min_le_iff] at hd
    exact no_incoming_endpoint hG o ho i hb hx hy hl hP hm hM
      (le_antisymm (hd.resolve_right ht.not_ge) hw')
  have h₆ : j = t.val := by
    have hmem := h₄ h₂
    rw [only_shadow hG o ho i hc hv hb t h₅] at hmem
    exact of_not_not fun h => Set.disjoint_left.mp (shadow_disjoint o ho i hc hv hb h) h₂ hmem
  rw [h₆]
  exact ⟨t.property,h₅⟩

end WP.Geometry.HyperbolicGaps.Normal
