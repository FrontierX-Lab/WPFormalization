import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPDevelopingGerm

/-! Translation germs on the original complex manifold charts. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff UpperHalfPlane MatrixGroups
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling
namespace Developing

open Function WP.Topology.SurfaceMarkedPointMotion
variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
variable [IsManifold 𝓘(ℂ) ∞ M]

omit [T2Space M] [IsManifold 𝓘(ℂ) ∞ M] in
private theorem translated {x : M} (f : M ≃ₜ M) (e : OpenPartialHomeomorph M ℂ)
    (he : e ∈ maximalAtlas 𝓘(ℂ) ∞ M)
    (a : ℂ) (h : ∀ᶠ z in 𝓝 x, z ∈ e.source ∧ f z ∈ e.source ∧ e (f z) = e z + a) :
    ∀ᶠ z in 𝓝 x, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f z := by
  filter_upwards [eventually_eventually_nhds.mpr h] with z hz
  obtain ⟨hs, ht, ha⟩ := hz.self_of_nhds
  have hv : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x : ℂ => x + a) (e z) :=
    contMDiffAt_iff_contDiffAt.mpr (contDiffAt_id.add contDiffAt_const)
  have hu := contMDiffAt_symm_of_mem_maximalAtlas he (e.map_source ht)
  apply (hu.comp_of_eq (hv.comp z (contMDiffAt_of_mem_maximalAtlas he hs))
    ha.symm).congr_of_eventuallyEq
  filter_upwards [hz] with w hw
  change f w = e.symm (e w + a)
  rw [← hw.2.2, e.left_inv hw.2.1]

omit [T2Space M] [IsManifold 𝓘(ℂ) ∞ M] in
theorem translation_regular {x : M} (f : M ≃ₜ M) (e : OpenPartialHomeomorph M ℂ)
    (he : e ∈ maximalAtlas 𝓘(ℂ) ∞ M)
    (a : ℂ) (h : ∀ᶠ z in 𝓝 x, z ∈ e.source ∧ f z ∈ e.source ∧ e (f z) = e z + a) :
    Regular f x := by
  refine ⟨translated f e he a h, translated f.symm e he (-a) ?_⟩
  have ht : Tendsto f.symm (𝓝 (f x)) (𝓝 x) := by
    simpa using f.symm.continuous.tendsto (f x)
  filter_upwards [ht.eventually h] with z hz
  rw [f.apply_symm_apply] at hz
  exact ⟨hz.2.1, hz.1, by rw [hz.2.2, add_neg_cancel_right]⟩

theorem move_near (U : Set M) (ho : IsOpen U) (x : M) (hx : x ∈ U) :
    ∀ᶠ y in 𝓝 x, ∃ e : M ≃ₜ M, Supported U e ∧ Regular e x ∧ e x = y := by
  let l := chartAt ℂ x
  have hs : x ∈ l.source := mem_chart_source ℂ x
  have ht : l x ∈ l.target := l.map_source hs
  have hv : l.target ∩ l.symm ⁻¹' U ∈ 𝓝 (l x) :=
    inter_mem (l.open_target.mem_nhds ht) ((l.symm.continuousAt ht).preimage_mem_nhds
      (ho.mem_nhds (by rw [l.left_inv hs]; exact hx)))
  obtain ⟨d, hd, hdv⟩ := Metric.mem_nhds_iff.mp hv
  let r := d / 3
  have hr : 0 < r := by unfold r; positivity
  let K := closedBall (l x) (2*r)
  have hK : K ⊆ l.target ∩ l.symm ⁻¹' U :=
    (closedBall_subset_ball (by unfold r; linarith : 2*r < d)).trans hdv
  have hkt : K ⊆ l.target := hK.trans inter_subset_left
  have hl : ∀ᶠ z in 𝓝 x, l z ∈ ball (l x) r :=
    (l.continuousAt hs).eventually (isOpen_ball.eventually_mem (mem_ball_self hr))
  filter_upwards [l.open_source.eventually_mem hs, hl] with y hy hy'
  obtain ⟨f, hf, hk⟩ := plateau (l x) (l y) r hr hy'
  have hfx : f (l x) = l y := by rw [hf _ (mem_ball_self hr)]; abel
  have hc : IsCompact K := isCompact_closedBall _ _
  obtain ⟨e, he, he'⟩ := exists_chart_supported_homeomorph l f K hc hkt
    (hk.mono (compl_subset_compl.mpr ball_subset_closedBall))
  refine ⟨e, ⟨l.symm '' K, hc.image_of_continuousOn (l.continuousOn_symm.mono hkt),
    image_subset_iff.mpr (hK.trans inter_subset_right), he⟩, ?_, ?_⟩
  · have hem : e x = y := by rw [he' x hs, hfx, l.left_inv hy]
    apply translation_regular e l (chart_mem_maximalAtlas x) (l y - l x)
    filter_upwards [l.open_source.eventually_mem hs, hl,
      e.continuous.continuousAt.eventually (l.open_source.eventually_mem (hem.symm ▸ hy)),
      f.continuous.continuousAt.comp (l.continuousAt hs) |>.eventually
        (l.open_target.eventually_mem (by
          change f (l x) ∈ l.target
          rw [hfx]
          exact l.map_source hy))] with z hz hz' hz'' hq
    change f (l z) ∈ l.target at hq
    exact ⟨hz, hz'', by rw [he' z hz, l.right_inv hq, hf _ hz']⟩
  · rw [he' x hs, hfx, l.left_inv hy]

end Developing
end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
