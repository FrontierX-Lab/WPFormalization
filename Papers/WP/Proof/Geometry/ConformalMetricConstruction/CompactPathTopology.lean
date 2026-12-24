import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveConcatenation
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.ChartDistance

/-! The original topology as the neighborhood topology of the weighted path infimum. -/

noncomputable section
set_option autoImplicit false
open Filter Metric Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M] [T2Space M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

omit [T2Space M] in
private theorem original_small_chart_ball_nhds (p : M) {ε : ℝ≥0∞} (hε : 0 < ε) :
    {q : M | intrinsicEDist w p q < ε} ∈ 𝓝 p := by
  obtain ⟨i, hp⟩ := A.cover p
  let e := A.chart i
  let z := e p
  have hz : z ∈ e.target := e.map_source hp
  obtain ⟨R, hR, hB⟩ := Metric.isOpen_iff.mp e.open_target z hz
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hK := isCompact_closedBall z r
  have hInside : closedBall z r ⊆ e.target := (closedBall_subset_ball (half_lt_self hR)).trans hB
  obtain ⟨b₀, hb₀⟩ := hK.exists_bound_of_continuousOn ((w.continuous i).mono hInside)
  let b := max b₀ 0
  have hb : 0 ≤ b := le_max_right _ _
  have hBound (x : ℂ) (hx : x ∈ closedBall z r) : w.weight i x ≤ b :=
    (le_abs_self _).trans ((Real.norm_eq_abs (w.weight i x) ▸ hb₀ x hx).trans (le_max_left _ _))
  have hDist : ContinuousAt (fun q : M ↦ dist (e p) (e q)) p :=
    continuousAt_const.dist ((e.continuousOn p hp).continuousAt (e.open_source.mem_nhds hp))
  have hT : Tendsto (fun q : M ↦ ENNReal.ofReal (Real.sqrt b * dist (e p) (e q))) (𝓝 p) (𝓝 0) := by
    have hCont : ContinuousAt (fun q : M ↦ ENNReal.ofReal (Real.sqrt b * dist (e p) (e q))) p :=
      ENNReal.continuous_ofReal.continuousAt.comp (continuousAt_const.mul hDist)
    change Tendsto _ (𝓝 p) (𝓝 (ENNReal.ofReal (Real.sqrt b * dist (e p) (e p)))) at hCont
    simpa only [dist_self, mul_zero, ENNReal.ofReal_zero] using hCont
  have hNb : e.source ∩ e ⁻¹' ball z r ∈ 𝓝 p :=
    (e.isOpen_inter_preimage isOpen_ball).mem_nhds ⟨hp, mem_ball_self hr⟩
  filter_upwards [hT.eventually (Iio_mem_nhds hε), hNb] with q hSmall hq
  exact (original_intrinsicEDist_le_chart_dist w i hp hq.1 hr.le hb hInside hBound
    hq.2.le).trans_lt hSmall

private theorem exists_original_intrinsic_ball_inside_nhds (p : M) {S : Set M} (hS : S ∈ 𝓝 p) :
    ∃ ε : ℝ≥0∞, 0 < ε ∧ {q : M | intrinsicEDist w p q < ε} ⊆ S := by
  obtain ⟨U, hUS, hU, hpU⟩ := mem_nhds_iff.mp hS
  obtain ⟨i, hp⟩ := A.cover p
  let e := A.chart i
  let z := e p
  let V := e.target ∩ e.symm ⁻¹' U
  have hV : IsOpen V := e.isOpen_inter_preimage_symm hU
  have hzV : z ∈ V := ⟨e.map_source hp, by simpa only [mem_preimage, z, e.left_inv hp] using hpU⟩
  obtain ⟨R, hR, hRV⟩ := Metric.isOpen_iff.mp hV z hzV
  let r := R / 2
  have hr : 0 < r := half_pos hR
  have hKV : closedBall z r ⊆ V := (closedBall_subset_ball (half_lt_self hR)).trans hRV
  have hInside : closedBall z r ⊆ e.target := hKV.trans inter_subset_left
  obtain ⟨m, hm, hWeight⟩ := (isCompact_closedBall z r).exists_forall_le'
    ((w.continuous i).mono hInside) (fun x hx ↦ w.positive i x (hInside hx))
  refine ⟨ENNReal.ofReal (Real.sqrt m * r),
    ENNReal.ofReal_pos.mpr (mul_pos (Real.sqrt_pos.mpr hm) hr), ?_⟩
  intro q hq
  have hqB : q ∈ e.symm '' ball z r := by
    by_contra hOut
    exact hq.not_ge
      (original_intrinsicEDist_lower_outside_chart w i hp hr hm.le hInside hWeight hOut)
  obtain ⟨x, hx, rfl⟩ := hqB
  exact hUS (hKV (ball_subset_closedBall hx)).2

/-- The path distance computed from the original global C¹ atlas curves
induces the original topology. Both inclusions use the same chart and
positive conformal weight, with no independent distance substituted. -/
theorem original_intrinsicEDist_nhds_basis (p : M) :
    (𝓝 p).HasBasis (fun ε : ℝ≥0∞ ↦ 0 < ε) (fun ε ↦ {q : M | intrinsicEDist w p q < ε}) := by
  refine ⟨fun S ↦ ⟨exists_original_intrinsic_ball_inside_nhds w p, ?_⟩⟩
  rintro ⟨ε, hε, hSub⟩
  exact mem_of_superset (original_small_chart_ball_nhds w p hε) hSub

end WP.V5.Geometry.ConformalNormal.MetricConstruction
