import Papers.WP.Proof.Local.JointCuspPacking
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalMetricBall
import Papers.WP.Proof.Geometry.NormalVolumeInjectivity.OriginalGeodesicLoop
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalExponentialComparison

/-! Metric minimizing segments for the intrinsic metric of the original atlas.
Closed balls are compact. A shortest broken geodesic can have no corner,
by differentiating the chart increment across a prospective corner. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {X : ProperPointedMeasured} (g : SmoothRealization X)

private theorem segment_length_lower {γ : ℝ → X} (hγ : letI := g.charts; IsC1Curve g.atlas γ)
    {a b : ℝ} (hab : a ≤ b) :
    letI := g.charts
    dist (γ a) (γ b) ≤ ∫ t in a..b, curveSpeed g.weight γ t := by
  let _ := g.charts
  let _ := g.analytic
  let f (s : ℝ) := a + (b - a) * s
  have h0 : f 0 = a := by simp [f]
  have h1 : f 1 = b := by simp [f]
  have hf : ContDiff ℝ 1 f := contDiff_const.add (contDiff_const.mul contDiff_id)
  have hd (s : ℝ) : HasDerivAt f (b - a) s := by
    simpa only [mul_one] using ((hasDerivAt_id' s).const_mul (b-a)).const_add a
  have hc := isC1Curve_comp_real hγ hf
  have h := intrinsicEDist_le_curveLength g.weight hc (congrArg γ h0) (congrArg γ h1)
  rw [← g.metric_eq, original_curveLength_eq_intervalIntegral g.weight hc] at h
  have hcont := continuous_curveSpeed g.weight hγ
  have hspeed (s : ℝ) :
      curveSpeed g.weight (γ ∘ f) s = (curveSpeed g.weight γ ∘ f) s * deriv f s := by
    rw [Function.comp_apply]
    rw [curveSpeed_comp_real g.weight hγ (hd s), abs_of_nonneg (sub_nonneg.mpr hab),
      (hd s).deriv, mul_comm]
  simp_rw [hspeed] at h
  rw [intervalIntegral.integral_comp_mul_deriv (f := f) (g := curveSpeed g.weight γ)
    (fun t _ => (hf.differentiable one_ne_zero t).hasDerivAt)
    (hf.continuous_deriv le_rfl).continuousOn hcont, h0, h1] at h
  exact (ENNReal.ofReal_le_ofReal_iff (intervalIntegral.integral_nonneg hab
    (fun t _ => original_curveSpeed_nonnegative g.weight γ t))).mp h

include g in
/-- Exact length midpoint obtained by minimizing distance to the target
on the closed half-radius ball about the initial point. -/
theorem intrinsic_exact_midpoint (x y : X) :
    ∃ z : X, dist x z = dist x y / 2 ∧ dist z y = dist x y / 2 := by
  let _ := g.charts
  let _ := g.analytic
  let r := dist x y / 2
  have hr : 0 ≤ r := by unfold r; positivity
  obtain ⟨z, hz, hmin⟩ := (isCompact_closedBall x r).exists_isMinOn
    ⟨x, mem_closedBall_self hr⟩ (continuous_id.dist (continuous_const (y := y))).continuousOn
  have hzx := mem_closedBall.mp hz
  rw [dist_comm] at hzx
  have hbound : ENNReal.ofReal (r + dist z y) ≤ intrinsicEDist g.weight x y := by
    simp only [intrinsicEDist, le_iInf_iff]
    intro γ hγ h0 h1
    have hc : Continuous (fun s => dist x (γ s)) := continuous_const.dist hγ.1
    have hmid : r ∈ Icc (dist x (γ 0)) (dist x (γ 1)) := by
      rw [h0, h1, dist_self]
      exact ⟨hr, half_le_self dist_nonneg⟩
    obtain ⟨s, hs, he⟩ := intermediate_value_Icc zero_le_one hc.continuousOn hmid
    change dist x (γ s) = r at he
    have hzy : dist z y ≤ dist (γ s) y :=
      hmin (mem_closedBall.mpr (by rw [dist_comm, he]))
    have hl := segment_length_lower g hγ hs.1
    have hu := segment_length_lower g hγ hs.2
    rw [h0, he] at hl
    rw [h1] at hu
    rw [original_curveLength_eq_intervalIntegral g.weight hγ]
    apply ENNReal.ofReal_le_ofReal
    have hC := continuous_curveSpeed g.weight hγ
    rw [← intervalIntegral.integral_add_adjacent_intervals (hC.intervalIntegrable 0 s)
      (hC.intervalIntegrable s 1)]
    exact add_le_add hl (hzy.trans hu)
  rw [← g.metric_eq] at hbound
  have hzy := (ENNReal.ofReal_le_ofReal_iff dist_nonneg).mp hbound
  have hxy := dist_triangle x z y
  unfold r at hzy hzx
  exact ⟨z, by linarith, by linarith⟩

private def ExactRay (x y : X) (γ : ℝ → X) : Prop :=
  letI := g.charts
  ∃ v : ℂ, InitialGeodesic g.weight x v γ ∧ γ 1 = y ∧
    Real.sqrt (pointWeight g.weight x) * ‖v‖ = dist x y

private theorem ray_lipschitz {x y : X} {γ : ℝ → X} (h : ExactRay g x y γ)
    {a b : ℝ} (hab : a ≤ b) :
    dist (γ a) (γ b) ≤ dist x y * (b - a) := by
  let _ := g.charts
  let _ := g.analytic
  obtain ⟨v, hv, _, he⟩ := h
  have hc : IsC1Curve g.atlas γ := ⟨hv.1.1, fun i => (hv.1.2 i).1.of_le (by simp)⟩
  refine (segment_length_lower g hc hab).trans_eq ?_
  simp_rw [initialGeodesic_curveSpeed_eq g.weight hv g.smooth, he]
  rw [intervalIntegral.integral_const, smul_eq_mul, mul_comm]

private theorem ray_minimizing {x y : X} {γ : ℝ → X} (h : ExactRay g x y γ) :
    IsN1MinimizingSegment x y γ := by
  let _ := g.charts
  have hcopy := h
  obtain ⟨_, hγ, h1, _⟩ := hcopy
  have h0 := hγ.2.1
  refine ⟨hγ.1.1, h0, h1, ?_⟩
  have step (s t : ℝ) (hs : 0 ≤ s) (ht : t ≤ 1) (hst : s ≤ t) :
      dist (γ s) (γ t) = dist x y * (t - s) := by
    apply le_antisymm (ray_lipschitz g h hst)
    have hl := ray_lipschitz g h hs
    have hu := ray_lipschitz g h ht
    rw [h0] at hl
    rw [h1] at hu
    linarith [dist_triangle x (γ s) (γ t), dist_triangle x (γ t) y]
  intro s hs t ht
  rcases le_total s t with hst | hts
  · rw [abs_sub_comm, abs_of_nonneg (sub_nonneg.mpr hst)]
    exact step s t hs.1 ht.2 hst
  · rw [dist_comm, abs_of_nonneg (sub_nonneg.mpr hts)]
    exact step t s ht.1 hs.2 hts

private theorem ray_local_exists (x y : X)
    (h : letI := g.charts; ENNReal.ofReal (dist x y) < globalInjectivityRadius g.weight) :
    ∃ γ, ExactRay g x y γ := by
  let _ := g.charts
  let _ := g.analytic
  obtain ⟨r, hr, hn⟩ := exists_original_normal_radius_gt g.weight x h
  obtain ⟨_, _, _, _, _, hl, _⟩ := exists_original_normal_inverse g.weight hn
  have pre (a : ℝ) (h₁ : dist x y < a) (h₂ : a < r) :
      ∃ v : ℂ, Real.sqrt (pointWeight g.weight x) * ‖v‖ < a ∧ exponential g.weight x v = y := by
    have hy : y ∈ ball x a := mem_ball.mpr (by rwa [dist_comm])
    rw [← original_exponential_image_eq_metric_ball X g x hn (dist_nonneg.trans_lt h₁) h₂] at hy
    obtain ⟨v, hv, he⟩ := hy
    exact ⟨v, (mem_tangentBall_iff_physical_norm g.weight x a v).mp hv, he⟩
  obtain ⟨a, ha, har⟩ := exists_between hr
  obtain ⟨v, hv, he⟩ := pre a ha har
  obtain ⟨γ, hγ, _⟩ := g.complete_geodesics x v
  refine ⟨γ, v, hγ, ?_, le_antisymm ?_ ?_⟩
  · simpa only [one_smul, he] using
      (exponential_smul_eq_geodesic g.weight g.complete_geodesics hγ 1).symm
  · by_contra! hgt
    obtain ⟨b, hb, hbv⟩ := exists_between hgt
    obtain ⟨w, hw, he'⟩ := pre b hb ((hbv.trans hv).trans har)
    have hwv := hl.injOn ((mem_tangentBall_iff_physical_norm g.weight x r w).mpr
      (((hw.trans hbv).trans hv).trans har))
      ((mem_tangentBall_iff_physical_norm g.weight x r v).mpr (hv.trans har))
      (he'.trans he.symm)
    subst w
    exact hbv.not_ge hw.le
  · have hu := original_intrinsicEDist_exponential_le g.weight g.complete_geodesics g.smooth x v
    rw [he, ← g.metric_eq] at hu
    exact (ENNReal.ofReal_le_ofReal_iff (by positivity)).mp hu

private theorem ray_local_unique {x y : X} {γ η : ℝ → X}
    (h : letI := g.charts; ENNReal.ofReal (dist x y) < globalInjectivityRadius g.weight)
    (hγ : ExactRay g x y γ) (hη : ExactRay g x y η) : γ = η := by
  let _ := g.charts
  obtain ⟨r, hr, hn⟩ := exists_original_normal_radius_gt g.weight x h
  obtain ⟨_, _, _, _, _, hl, _⟩ := exists_original_normal_inverse g.weight hn
  obtain ⟨v, hv, hv1, hvd⟩ := hγ
  obtain ⟨w, hw, hw1, hwd⟩ := hη
  have he : exponential g.weight x v = exponential g.weight x w := by
    simpa only [one_smul, hv1, hw1] using (exponential_smul_eq_geodesic g.weight
      g.complete_geodesics hv 1).trans ((hv1.trans hw1.symm).trans
        (exponential_smul_eq_geodesic g.weight g.complete_geodesics hw 1).symm)
  have hvw := hl.injOn ((mem_tangentBall_iff_physical_norm g.weight x r v).mpr (hvd.trans_lt hr))
    ((mem_tangentBall_iff_physical_norm g.weight x r w).mpr (hwd.trans_lt hr)) he
  subst w
  exact (g.complete_geodesics x v).unique hv hw

private theorem opposite_initial_velocities (z : X) {γ η : ℝ → X} {v w : ℂ}
    (hv : letI := g.charts; InitialGeodesic g.weight z v γ)
    (hw : letI := g.charts; InitialGeodesic g.weight z w η)
    {d : ℝ} (h₁ : letI := g.charts; Real.sqrt (pointWeight g.weight z) * ‖v‖ = d)
    (h₂ : letI := g.charts; Real.sqrt (pointWeight g.weight z) * ‖w‖ = d)
    (hmin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * d * s ≤ dist (γ s) (η s)) :
    -v = w := by
  let _ := g.charts
  let _ := g.analytic
  let i := chartIndex g.atlas z
  let e := g.atlas.chart i
  let a := Real.sqrt (pointWeight g.weight z)
  have ha : 0 < a := Real.sqrt_pos.mpr (pointWeight_pos g.weight z)
  have hz : z ∈ e.source := chartIndex_mem g.atlas z
  have hD {σ : ℝ → X} {u : ℂ} (h : InitialGeodesic g.weight z u σ) :
      HasDerivAt (e ∘ σ) u 0 := by
    have h0 : σ 0 ∈ e.source := h.2.1.symm ▸ hz
    have hd : DifferentiableAt ℝ (e ∘ σ) 0 :=
      (((h.1.2 i).1 0 h0).contDiffAt ((e.open_source.preimage h.1.1).mem_nhds h0)).differentiableAt
        (by simp)
    rw [← h.2.2]
    exact hd.hasFDerivAt.hasDerivAt
  let F (s : ℝ) := e (γ s) - e (η s)
  have hD₀ : HasDerivAt F (v - w) 0 := (hD hv).sub (hD hw)
  have hS : Tendsto (slope F 0) (𝓝[>] 0) (𝓝 (v - w)) :=
    hD₀.tendsto_slope.mono_left (nhdsWithin_mono _ (fun _ hs => hs.ne'))
  have hlim : 2 * d ≤ a * ‖v - w‖ := by
    have ht : Tendsto (fun b : ℝ => b * ‖v - w‖) (𝓝[>] a) (𝓝 (a * ‖v - w‖)) :=
      (continuousWithinAt_id.mul continuousWithinAt_const).tendsto
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with b hb
    change a < b at hb
    have hwb : g.weight.weight i (e z) < b ^ 2 := by
      have h := (sq_lt_sq₀ ha.le (ha.trans hb).le).mpr hb
      unfold a at h
      rw [Real.sq_sqrt (pointWeight_pos g.weight z).le] at h
      exact h
    have hcont := (g.weight.continuous i).continuousAt (e.open_target.mem_nhds (e.map_source hz))
    have hnh : e.target ∩ g.weight.weight i ⁻¹' Iio (b ^ 2) ∈ 𝓝 (e z) :=
      inter_mem (e.open_target.mem_nhds (e.map_source hz)) (hcont (Iio_mem_nhds hwb))
    obtain ⟨r, hr, hball⟩ := nhds_basis_closedBall.mem_iff.mp hnh
    have hnear {σ : ℝ → X} {u : ℂ} (h : InitialGeodesic g.weight z u σ) :
        ∀ᶠ s in 𝓝[>] (0 : ℝ), σ s ∈ e.source ∧ e (σ s) ∈ ball (e z) (r / 3) := by
      have hn : Tendsto σ (𝓝[>] 0) (𝓝 z) := h.2.1 ▸ h.1.1.continuousWithinAt.tendsto
      exact (hn.eventually_mem (e.open_source.mem_nhds hz)).and
        (((e.continuousAt hz).tendsto.comp hn).eventually_mem (ball_mem_nhds _ (by positivity)))
    apply ge_of_tendsto (hS.norm.const_mul b)
    filter_upwards [hnear hv, hnear hw, hmin, self_mem_nhdsWithin] with s hγ hη h hs
    change 0 < s at hs
    have hp := mem_ball.mp hγ.2
    have hq := mem_ball.mp hη.2
    have hsub : closedBall (e (γ s)) (2 * r / 3) ⊆ closedBall (e z) r := by
      intro p hpr
      exact mem_closedBall.mpr (by
        linarith [dist_triangle p (e (γ s)) (e z), mem_closedBall.mp hpr])
    have hclose : dist (e (η s)) (e (γ s)) ≤ 2 * r / 3 := by
      linarith [dist_triangle_right (e (η s)) (e (γ s)) (e z)]
    have hu := original_intrinsicEDist_le_chart_dist g.weight i hγ.1 hη.1
      (by positivity : 0 ≤ 2 * r / 3) (sq_nonneg b)
      (fun _ hp' => (hball (hsub hp')).1) (fun _ hp' => (hball (hsub hp')).2.le) hclose
    rw [← g.metric_eq, Real.sqrt_sq (ha.trans hb).le] at hu
    have hbound : 2 * d * s ≤ b * dist (e (γ s)) (e (η s)) :=
      h.trans ((ENNReal.ofReal_le_ofReal_iff (mul_nonneg (ha.trans hb).le dist_nonneg)).mp hu)
    have h0 : F 0 = 0 := by simp only [F, hv.2.1, hw.2.1, sub_self]
    change 2 * d ≤ b * ‖slope F 0 s‖
    rw [slope_def_module, h0, sub_zero, sub_zero, norm_smul, Real.norm_of_nonneg
      (inv_nonneg.mpr hs.le)]
    rw [dist_eq_norm] at hbound
    change 2 * d ≤ b * (s⁻¹ * ‖e (γ s) - e (η s)‖)
    convert (le_div_iff₀ hs).mpr hbound using 1
    ring
  have hn : ‖v‖ = ‖w‖ := mul_left_cancel₀ ha.ne' (h₁.trans h₂.symm)
  have hd : 2 * ‖v‖ ≤ ‖v - w‖ := by
    apply le_of_mul_le_mul_left _ ha
    rw [mul_left_comm]
    exact (congrArg (2 * ·) h₁).trans_le hlim
  have hsq := (sq_le_sq₀ (by positivity : 0 ≤ 2 * ‖v‖) (norm_nonneg _)).mpr hd
  have hp := parallelogram_law_with_norm ℝ v w
  rw [← hn] at hp
  have : ‖v + w‖ ^ 2 = 0 := by nlinarith [sq_nonneg ‖v + w‖]
  rw [add_comm v w] at this
  exact neg_eq_of_add_eq_zero_left (norm_eq_zero.mp (sq_eq_zero_iff.mp this))

private theorem ray_normalized {x z : X} {d t : ℝ} (ht : 0 < t)
    (hx : dist z x = d * t) (h : ∃ γ, ExactRay g z x γ) :
    letI := g.charts
    ∃ (v : ℂ) (γ : ℝ → X), InitialGeodesic g.weight z v γ ∧
      Real.sqrt (pointWeight g.weight z) * ‖v‖ = d ∧ γ t = x ∧
      ∀ s ≤ t, dist (γ s) x ≤ d * (t - s) := by
  let _ := g.charts
  obtain ⟨γ, hγ⟩ := h
  have hcopy := hγ
  obtain ⟨v, hv, he, hspeed⟩ := hcopy
  refine ⟨_, _, initialGeodesic_rescale g.weight hv t⁻¹, ?_, ?_, ?_⟩
  · rw [norm_smul, Real.norm_of_nonneg (inv_nonneg.mpr ht.le), mul_left_comm, hspeed, hx]
    field_simp
  · rwa [inv_mul_cancel₀ ht.ne']
  · intro s hs
    have hs' : t⁻¹ * s ≤ 1 := by rwa [inv_mul_le_iff₀ ht, mul_one]
    have hu := ray_lipschitz g hγ hs'
    rw [he, hx] at hu
    refine hu.trans_eq ?_
    field_simp

private theorem ray_through_point {x y z : X} {t : ℝ} (ht : 0 < t) (ht' : t < 1)
    (hx : dist z x = dist x y * t) (hy : dist z y = dist x y * (1 - t))
    (h₁ : ∃ γ, ExactRay g z x γ) (h₂ : ∃ γ, ExactRay g z y γ) :
    ∃ γ, ExactRay g x y γ ∧ γ t = z := by
  let _ := g.charts
  let _ := g.analytic
  obtain ⟨v, γ, hv, hvs, hγ, hvd⟩ := ray_normalized g ht hx h₁
  obtain ⟨w, η, hw, hws, hη, hwd⟩ := ray_normalized g (sub_pos.mpr ht') hy h₂
  have hmin : ∀ᶠ s in 𝓝[>] (0 : ℝ), 2 * dist x y * s ≤ dist (γ s) (η s) := by
    filter_upwards [Ioc_mem_nhdsGT ht, Ioc_mem_nhdsGT (sub_pos.mpr ht')] with s hs hs'
    have hleft := hvd s hs.2
    rw [dist_comm] at hleft
    linarith [hwd s hs'.2, dist_triangle x (γ s) (η s), dist_triangle x (η s) y]
  have he := opposite_initial_velocities g z hv hw hvs hws hmin
  have hflip := initialGeodesic_rescale g.weight hw (-1)
  rw [neg_one_smul, ← he, neg_neg] at hflip
  have hf : (fun s => η (-1 * s)) = γ := (g.complete_geodesics z v).unique hflip hv
  let σ (s : ℝ) := η (s + -t)
  have h₀ : σ 0 = x := by
    simpa only [σ, zero_add, neg_one_mul] using (congrFun hf t).trans hγ
  have h₁' : σ 1 = y := by simpa only [σ, sub_eq_add_neg] using hη
  have ht₀ : σ t = z := by simp [σ, hw.2.1]
  let u := fderiv ℝ ((g.atlas.chart (chartIndex g.atlas x)) ∘ σ) 0 (1 : ℝ)
  have hu : InitialGeodesic g.weight x u σ :=
    ⟨isGeodesicCurve_translate g.weight hw.1 (-t), h₀, rfl⟩
  refine ⟨σ, ⟨u, hu, h₁', ?_⟩, ht₀⟩
  have hc : IsC1Curve g.atlas η := ⟨hw.1.1, fun i => (hw.1.2 i).1.of_le (by simp)⟩
  rw [← initialGeodesic_curveSpeed_eq g.weight hu g.smooth 0]
  change curveSpeed g.weight (η ∘ fun s => s + -t) 0 = _
  rw [curveSpeed_comp_real g.weight hc ((hasDerivAt_id' (0 : ℝ)).add_const (-t)),
    abs_one, one_mul, initialGeodesic_curveSpeed_eq g.weight hw g.smooth, hws]

private theorem exact_ray_exists {ε : ℝ} (hε : 0 < ε)
    (hi : letI := g.charts; ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight) (x y : X) :
    ∃ γ, ExactRay g x y γ := by
  let _ := g.charts
  obtain ⟨n, hn⟩ := exists_nat_gt (dist x y / ε)
  have hlt : dist x y < (n : ℝ) * ε := (div_lt_iff₀ hε).mp hn
  clear hn
  induction n generalizing x y with
  | zero =>
    simp only [Nat.cast_zero, zero_mul] at hlt
    exact (dist_nonneg.not_gt hlt).elim
  | succ n ih =>
    by_cases hs : dist x y < ε
    · exact ray_local_exists g x y ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hs |>.trans_le hi)
    obtain ⟨z, hzx, hzy⟩ := intrinsic_exact_midpoint g x y
    rw [dist_comm] at hzx
    rw [Nat.cast_succ, add_mul, one_mul] at hlt
    have hn : 1 ≤ n := by
      by_contra! hn'
      have hz : n = 0 := by omega
      simp only [hz, Nat.cast_zero, zero_mul, zero_add] at hlt
      exact hs hlt
    have hne : ε ≤ (n : ℝ) * ε :=
      le_mul_of_one_le_left hε.le (by exact_mod_cast hn)
    have hx := ih z x (by linarith)
    have hy := ih z y (by linarith)
    obtain ⟨γ, hγ, _⟩ := ray_through_point g (t := 1/2) (x := x) (z := z) (y := y)
      (by norm_num) (by norm_num) (by linarith) (by linarith) hx hy
    exact ⟨γ, hγ⟩

/-- Minimizing segments for the actual smooth intrinsic distance. The
uniqueness scale is the original normal injectivity radius in the same
atlas. No curvature comparison or triangulation input is needed. -/
theorem actual_normal_minimizing_segment_comparison : NormalMinimizingSegmentComparison := by
  intro X g
  let _ := g.charts
  intro _ ε hε hi x y
  obtain ⟨γ, hγ⟩ := exact_ray_exists g hε hi x y
  have hm := ray_minimizing g hγ
  refine ⟨γ, hm, ?_⟩
  intro hxy η hη t ht
  rcases ht.1.eq_or_lt with ht₀ | ht₀
  · rw [← ht₀, hη.2.1, hm.2.1]
  rcases ht.2.eq_or_lt with ht₁ | ht₁
  · rw [ht₁, hη.2.2.1, hm.2.2.1]
  have hx := hη.2.2.2 t ht 0 (by simp)
  have hy := hη.2.2.2 t ht 1 (by simp)
  rw [hη.2.1, sub_zero, abs_of_pos ht₀] at hx
  rw [hη.2.2.1, abs_sub_comm, abs_of_pos (sub_pos.mpr ht₁)] at hy
  obtain ⟨σ, hσ, he⟩ := ray_through_point g ht₀ ht₁ hx hy
    (exact_ray_exists g hε hi (η t) x) (exact_ray_exists g hε hi (η t) y)
  have hlt := ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hxy).trans_le hi
  exact he.symm.trans (congrFun (ray_local_unique g hlt hσ hγ) t)

end WP.V5.Spectral.PlanarCutoffs

end

/-! Squared distance comparison for the original smooth metric. The
radial variation of the angular energy has nonnegative derivative up to
half the sine comparison scale. -/

noncomputable section
set_option autoImplicit false
open Set Filter Metric MeasureTheory
open scoped ENNReal Topology Manifold ContDiff InnerProductSpace

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.MeasuredGeometry WP.V5.Geometry.ConformalNormal
open WP.V5.Geometry.ConformalNormal.MetricConstruction

/-- The radial Jacobi field is increasing up to the first quarter-period.
Only an upper bound on the curvature of the radial line is used. -/
theorem jacobi_derivative_before_quarter {K R : ℝ} (hK : 0 < K) (hR : 0 < R)
    (hsmall : Real.sqrt K * R < Real.pi / 2) {b b' κ : ℝ → ℝ}
    (hB : ∀ t ∈ Icc 0 R, HasDerivAt b (b' t) t)
    (hB' : ∀ t ∈ Icc 0 R, HasDerivAt b' (-κ t * b t) t)
    (hb₀ : b 0 = 0) (hb₁ : b' 0 = 1) (hκ : ∀ t ∈ Icc 0 R, κ t ≤ K) :
    0 < b R ∧ 0 < b' R := by
  let a := Real.sqrt K
  have ha : 0 < a := Real.sqrt_pos.mpr hK
  have ha₂ : a ^ 2 = K := Real.sq_sqrt hK.le
  have hmono (τ : ℝ) (hτ : τ ≤ R) (hpos : ∀ t ∈ Ioo 0 τ, 0 < b' t) :
      StrictMonoOn b (Icc 0 τ) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc _ _)
    · exact fun t ht => (hB t ⟨ht.1, ht.2.trans hτ⟩).continuousAt.continuousWithinAt
    rw [interior_Icc]
    intro t ht
    rw [(hB t ⟨ht.1.le, ht.2.le.trans hτ⟩).deriv]
    exact hpos t ht
  have hpos (t : ℝ) (ht : t ∈ Icc 0 R) : 0 < b' t := by
    by_contra! hneg
    let Z := Icc (0 : ℝ) R ∩ b' ⁻¹' Iic 0
    have hc : ContinuousOn b' (Icc 0 R) :=
      fun x hx => (hB' x hx).continuousAt.continuousWithinAt
    have hZ : IsCompact Z := isCompact_Icc.of_isClosed_subset
      (hc.preimage_isClosed_of_isClosed isClosed_Icc isClosed_Iic) inter_subset_left
    obtain ⟨τ, hz⟩ := hZ.exists_isLeast ⟨t, ht, hneg⟩
    have hτR := hz.1.1.2
    have hd : b' τ ≤ 0 := hz.1.2
    have hτ : 0 < τ := lt_of_le_of_ne hz.1.1.1 (fun e => by rw [← e, hb₁] at hd; linarith)
    have hstrict := hmono τ hτR (fun x hx => by
      by_contra! h
      exact hx.2.not_ge (hz.2 ⟨⟨hx.1.le, hx.2.le.trans hτR⟩, h⟩))
    have hb (x : ℝ) (hx : x ∈ Ioc 0 τ) : 0 < b x := hb₀ ▸
      hstrict ⟨le_rfl, hτ.le⟩ ⟨hx.1.le, hx.2⟩ hx.1
    have has (x : ℝ) (hx : x ∈ Ioc 0 τ) : 0 < a * x ∧ a * x < Real.pi / 2 :=
      ⟨mul_pos ha hx.1, (mul_le_mul_of_nonneg_left (hx.2.trans hτR) ha.le).trans_lt hsmall⟩
    have hs (x : ℝ) (hx : x ∈ Ioc 0 τ) : 0 < Real.sin (a * x) :=
      Real.sin_pos_of_pos_of_lt_pi (has x hx).1 ((has x hx).2.trans (half_lt_self Real.pi_pos))
    let W (x : ℝ) := b' x * Real.sin (a * x) - b x * (a * Real.cos (a * x))
    have hW (x : ℝ) (hx : x ∈ Icc 0 τ) :
        HasDerivAt W ((K - κ x) * b x * Real.sin (a * x)) x := by
      have hxr : x ∈ Icc 0 R := ⟨hx.1, hx.2.trans hτR⟩
      have hax : HasDerivAt (fun y : ℝ => a * y) a x := by
        simpa using (hasDerivAt_id' x).const_mul a
      have hD := ((hB' x hxr).fun_mul hax.sin).sub
        ((hB x hxr).fun_mul (hax.cos.const_mul a))
      convert hD using 1
      rw [← ha₂]
      ring
    have hm : MonotoneOn W (Icc 0 τ) := by
      apply monotoneOn_of_deriv_nonneg (convex_Icc 0 τ)
      · exact fun x hx => (hW x hx).continuousAt.continuousWithinAt
      · exact fun x hx => (hW x (interior_subset hx)).differentiableAt.differentiableWithinAt
      rw [interior_Icc]
      intro x hx
      rw [(hW x ⟨hx.1.le, hx.2.le⟩).deriv]
      have hxt : x ∈ Ioc 0 τ := ⟨hx.1, hx.2.le⟩
      exact mul_nonneg (mul_nonneg (sub_nonneg.mpr (hκ x ⟨hx.1.le, hx.2.le.trans hτR⟩))
        (hb x hxt).le) (hs x hxt).le
    have hwt := hm ⟨le_rfl, hτ.le⟩ ⟨hτ.le, le_rfl⟩ hτ.le
    have hlast : τ ∈ Ioc 0 τ := ⟨hτ, le_rfl⟩
    have hcτ := Real.cos_pos_of_mem_Ioo (x := a * τ)
      ⟨by linarith [(has τ hlast).1, Real.pi_pos], (has τ hlast).2⟩
    have hp := mul_pos (hb τ hlast) (mul_pos ha hcτ)
    have hn := mul_nonpos_of_nonpos_of_nonneg hd (hs τ hlast).le
    simp only [W, mul_zero, Real.sin_zero, hb₀, zero_mul, sub_zero] at hwt
    linarith
  have hm := hmono R le_rfl (fun t ht => hpos t ⟨ht.1.le, ht.2.le⟩)
  have h := hm ⟨le_rfl, hR.le⟩ ⟨hR.le, le_rfl⟩ hR
  rw [hb₀] at h
  exact ⟨h, hpos _ ⟨hR.le, le_rfl⟩⟩

open private normalFrame_weighted_norm_sq
  from Papers.WP.Proof.Geometry.ConformalMetricConstruction.NormalCoordinates.NormalFrameComparison

variable {X : ProperPointedMeasured} (g : SmoothRealization X)

set_option maxHeartbeats 1200000 in
-- Polar differentiation involves both the actual and the normalized chart vectors.
private theorem radial_energy_derivative {o : X} {K r : ℝ} (hK : 0 < K)
    (hκ : letI := g.charts; ∀ p : X, gaussianCurvature g.weight p ≤ K)
    (h : letI := g.charts; IsNormalRadius g.weight o r) (i : ℕ) (x u : ℂ)
    (hx : letI := g.charts; x ∈ (tangentBall g.weight o r : Set ℂ))
    (hsmall : letI := g.charts; Real.sqrt K * (Real.sqrt (pointWeight g.weight o) * ‖x‖) <
      Real.pi / 2)
    (hi : letI := g.charts; exponential g.weight o x ∈ (g.atlas.chart i).source) :
    letI := g.charts
    let F := (g.atlas.chart i) ∘ exponential g.weight o
    ∃ d : ℝ, 0 ≤ d ∧ HasDerivAt (fun s : ℝ => g.weight.weight i (F (s • x)) *
      ‖fderiv ℝ F (s • x) (s • u)‖ ^ 2) d 1 := by
  let _ := g.charts
  let _ := g.analytic
  intro F
  let w := g.weight
  let E := exponential w o
  let e := g.atlas.chart i
  by_cases hx₀ : x = 0
  · subst x
    let C := w.weight i (F 0) * ‖fderiv ℝ F 0 u‖ ^ 2
    have hc : 0 ≤ C := mul_nonneg (w.positive i _ (e.map_source hi)).le (sq_nonneg _)
    have hd := ((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const C
    refine ⟨_, by positivity, hd.congr_of_eventuallyEq ?_⟩
    filter_upwards with s
    simp only [smul_zero, map_smul, norm_smul, Real.norm_eq_abs, mul_pow, sq_abs, C, w,
      Pi.pow_apply]
    ring
  let m := pointWeight w o
  have hm : 0 < m := pointWeight_pos w o
  let t := Real.sqrt m * ‖x‖
  have ht : 0 < t := mul_pos (Real.sqrt_pos.mpr hm) (norm_pos_iff.mpr hx₀)
  let v := t⁻¹ • x
  have hEq : t • v = x := by simp only [v, smul_smul, mul_inv_cancel₀ ht.ne', one_smul]
  have hS : t ^ 2 = m * ‖x‖ ^ 2 := by unfold t; rw [mul_pow, Real.sq_sqrt hm.le]
  have hUnit : m * ‖v‖ ^ 2 = 1 := by
    rw [show v = t⁻¹ • x from rfl, norm_smul, Real.norm_eq_abs,
      abs_of_nonneg (inv_nonneg.mpr ht.le), mul_pow, mul_left_comm, ← hS, ← mul_pow,
      inv_mul_cancel₀ ht.ne', one_pow]
  have hv : v ≠ 0 := fun he => hx₀ (by rw [← hEq, he, smul_zero])
  have hvn : Real.sqrt m * ‖v‖ = 1 := by
    apply (sq_eq_sq₀ (by positivity) zero_le_one).mp
    rw [mul_pow, Real.sq_sqrt hm.le, hUnit, one_pow]
  let b := originalNormalAngularCoefficient w o v
  let κ (s : ℝ) := gaussianCurvature w (E (s • v))
  have hr : t < r := (mem_tangentBall_iff_physical_norm w o r x).mp hx
  have hs := IsNormalRadius.smoothExponentialRadius w h
  have hB (s : ℝ) (hs' : s ∈ Icc 0 t) :
      HasDerivAt b (deriv b s) s ∧ HasDerivAt (deriv b) (-κ s * b s) s := by
    have hv' : s • v ∈ (tangentBall w o r : Set ℂ) := by
      rw [mem_tangentBall_iff_physical_norm, norm_smul, Real.norm_of_nonneg hs'.1,
        mul_left_comm, hvn, mul_one]
      exact hs'.2.trans_lt hr
    exact hasDerivAt_original_normal_angular_jacobi w g.complete_geodesics g.smooth hs hv' hUnit
  obtain ⟨hb₀, hb₁⟩ := original_normal_angular_jacobi_initial w g.complete_geodesics
    g.smooth hs hUnit
  have hp := jacobi_derivative_before_quarter hK ht hsmall
    (fun a ha => (hB a ha).1) (fun a ha => (hB a ha).2) hb₀ hb₁.deriv (fun a _ => hκ _)
  have htn : HasDerivAt (fun s : ℝ => s * t) t 1 := by
    simpa using (hasDerivAt_id' (1 : ℝ)).mul_const t
  have hb' : HasDerivAt b (deriv b t) (1 * t) := by
    rw [one_mul]
    exact (hB t ⟨ht.le, le_rfl⟩).1
  let C := (u / v).re ^ 2
  let D := (u / v).im ^ 2 / t ^ 2
  have hc : 0 ≤ C := sq_nonneg _
  have hd : 0 ≤ D := by unfold D; positivity
  have he := (((hasDerivAt_id' (1 : ℝ)).pow 2).mul_const C).add
    (((hb'.comp (1 : ℝ) htn).pow 2).mul_const D)
  refine ⟨_, ?_, he.congr_of_eventuallyEq ?_⟩
  · simp only [Function.comp_apply, one_mul]
    positivity [hp.1, hp.2]
  have hn : ∀ᶠ s in 𝓝 (1 : ℝ), s • x ∈ (tangentBall w o r : Set ℂ) ∧
      E (s • x) ∈ e.source := by
    have he' : ContinuousAt E x :=
      ((contMDiffOn_original_exponential w h).continuousOn x hx).continuousAt
      ((tangentBall w o r).isOpen.mem_nhds hx)
    have ht' : Tendsto (fun s : ℝ => s • x) (𝓝 1) (𝓝 x) := by
      have h : Continuous (fun s : ℝ => s • x) := continuous_id.smul continuous_const
      simpa only [one_smul] using h.tendsto (1 : ℝ)
    exact (ht'.eventually_mem ((tangentBall w o r).isOpen.mem_nhds hx)).and
      ((he'.tendsto.comp ht').eventually_mem (e.open_source.mem_nhds hi))
  filter_upwards [hn, Ioi_mem_nhds zero_lt_one] with s hsx hsp
  change 0 < s at hsp
  have hq : (s * t) • v = s • x := by rw [mul_smul, hEq]
  obtain ⟨V, hV, hJ, hSpeed⟩ := exists_original_exponential_radial_angular_frame
    w g.complete_geodesics g.smooth hs i hUnit (mul_pos hsp ht)
    (by rw [hq]; exact hsx.1) (by rw [hq]; exact hsx.2)
  have hnorm := normalFrame_weighted_norm_sq hv hV hJ hSpeed u
  rw [hq, hUnit] at hnorm
  change w.weight i (F (s • x)) * ‖fderiv ℝ F (s • x) (s • u)‖ ^ 2 =
    s ^ 2 * C + b (s * t) ^ 2 * D
  rw [map_smul, norm_smul, Real.norm_of_nonneg hsp.le, mul_pow, mul_left_comm, hnorm]
  unfold C D b
  field_simp

private theorem local_geodesic_extension (hconn : IsConnected (univ : Set X)) {x y : X} {γ : ℝ → X}
    (hγ : IsN1MinimizingSegment x y γ)
    {ε : ℝ} (hε : 0 < ε)
    (hi : letI := g.charts; ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight)
    {t : ℝ} (ht : t ∈ Ioo (0 : ℝ) 1) :
    letI := g.charts
    ∃ σ, IsGeodesicCurve g.weight σ ∧ γ =ᶠ[𝓝 t] σ := by
  let _ := g.charts
  have hc : Continuous (fun s => dist (γ s) (γ t)) := hγ.1.dist continuous_const
  have hn : Ioo 0 1 ∩ (fun s => dist (γ s) (γ t)) ⁻¹' Iio (ε / 2) ∈ 𝓝 t :=
    inter_mem (Ioo_mem_nhds ht.1 ht.2) (hc.continuousAt (Iio_mem_nhds (by
      simpa using half_pos hε)))
  obtain ⟨a', b', ht', hab⟩ := mem_nhds_iff_exists_Ioo_subset.mp hn
  obtain ⟨a, ha', ha⟩ := exists_between ht'.1
  obtain ⟨b, hb, hb'⟩ := exists_between ht'.2
  have hp := hab (show a ∈ Ioo a' b' from ⟨ha', ha.trans ht'.2⟩)
  have hq := hab (show b ∈ Ioo a' b' from ⟨ht'.1.trans hb, hb'⟩)
  have hd : dist (γ a) (γ b) < ε := by
    have h₁ : dist (γ a) (γ t) < ε / 2 := hp.2
    have h₂ : dist (γ b) (γ t) < ε / 2 := hq.2
    linarith [dist_triangle_right (γ a) (γ b) (γ t)]
  have hlt := ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hd).trans_le hi
  obtain ⟨η, hη⟩ := ray_local_exists g (γ a) (γ b) hlt
  have hm := ray_minimizing g hη
  obtain ⟨_, hv, _, _⟩ := hη
  let l := b - a
  have hl : 0 < l := sub_pos.mpr (ha.trans hb)
  let f (s : ℝ) := a + l * s
  have hf (s : ℝ) (hs : s ∈ Icc (0 : ℝ) 1) : f s ∈ Icc (0 : ℝ) 1 := by
    have h₁ := mul_nonneg hl.le hs.1
    have h₂ := mul_le_of_le_one_right hl.le hs.2
    exact ⟨hp.1.1.le.trans (le_add_of_nonneg_right h₁), (show f s ≤ b by
      unfold f; linarith [show l = b - a by rfl]).trans hq.1.2.le⟩
  have hcomp : IsN1MinimizingSegment (γ a) (γ b) (γ ∘ f) := by
    refine ⟨hγ.1.comp (by unfold f; fun_prop), by simp [f], by simp [f, l], ?_⟩
    intro s hs u hu
    rw [Function.comp_apply, Function.comp_apply, hγ.2.2.2 _ (hf _ hs) _ (hf _ hu),
      hγ.2.2.2 _ ⟨hp.1.1.le, hp.1.2.le⟩ _ ⟨hq.1.1.le, hq.1.2.le⟩,
      show f s - f u = l * (s - u) by unfold f; ring,
      abs_mul, abs_of_pos hl, abs_sub_comm a b, abs_of_pos (sub_pos.mpr (ha.trans hb))]
    exact (mul_assoc _ _ _).symm
  obtain ⟨_, _, heq⟩ := actual_normal_minimizing_segment_comparison X g hconn ε hε hi (γ a) (γ b)
  have he := (heq hd _ hcomp).trans (heq hd _ hm).symm
  let σ (s : ℝ) := η (l⁻¹ * (s + -a))
  refine ⟨σ, isGeodesicCurve_translate g.weight
    (isGeodesicCurve_rescale g.weight hv.1 l⁻¹) (-a), ?_⟩
  filter_upwards [Ioo_mem_nhds ha hb] with s hs
  have harg : l⁻¹ * (s + -a) ∈ Icc (0 : ℝ) 1 := by
    refine ⟨mul_nonneg (inv_nonneg.mpr hl.le) (by linarith [hs.1]), ?_⟩
    rw [inv_mul_le_iff₀ hl, mul_one]
    unfold l
    linarith [hs.2]
  have e := he harg
  change γ (a + l * (l⁻¹ * (s + -a))) = σ s at e
  rwa [← mul_assoc, mul_inv_cancel₀ hl.ne', one_mul, show a + (s + -a) = s by ring] at e

private theorem normal_inverse_point {o p : X} {r : ℝ} {B : X → ℂ}
    (hB : letI := g.charts; LeftInvOn B (exponential g.weight o) (tangentBall g.weight o r))
    (hr : dist p o < r)
    (hi : letI := g.charts; ENNReal.ofReal (dist p o) < globalInjectivityRadius g.weight) :
    letI := g.charts
    B p ∈ (tangentBall g.weight o r : Set ℂ) ∧
      exponential g.weight o (B p) = p ∧
      Real.sqrt (pointWeight g.weight o) * ‖B p‖ = dist p o := by
  let _ := g.charts
  rw [dist_comm] at hr hi
  obtain ⟨γ, v, hv, h₁, he⟩ := ray_local_exists g o p hi
  have hm := (mem_tangentBall_iff_physical_norm g.weight o r v).mpr (he.trans_lt hr)
  have hx : exponential g.weight o v = p := by
    simpa only [one_smul, h₁] using exponential_smul_eq_geodesic g.weight g.complete_geodesics hv 1
  have hq : B p = v := by simpa only [hx] using hB hm
  rw [hq, dist_comm]
  exact ⟨hm, hx, he⟩

private theorem geodesic_contMDiff {γ : ℝ → X} (hγ : letI := g.charts;
    IsGeodesicCurve g.weight γ) :
    letI := g.charts
    ContMDiff 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ γ := by
  let _ := g.charts
  let _ := g.analytic
  let _ : IsManifold 𝓘(ℝ, ℂ) ∞ X :=
    WP.V5.Spectral.NormalWeakH1.isManifold_real_of_complex_analytic
  intro t
  let i := chartIndex g.atlas (γ t)
  let e := g.atlas.chart i
  have hs : γ t ∈ e.source := chartIndex_mem _ _
  have hn := (e.open_source.preimage hγ.1).mem_nhds hs
  have hmax : e ∈ IsManifold.maximalAtlas 𝓘(ℝ, ℂ) ∞ X :=
    IsManifold.subset_maximalAtlas (g.atlas.mem_atlas i)
  have he := (contMDiffOn_symm_of_mem_maximalAtlas hmax).contMDiffAt
    (e.open_target.mem_nhds (e.map_source hs))
  have hz : ContMDiffAt 𝓘(ℝ) 𝓘(ℝ, ℂ) ∞ (e ∘ γ) t :=
    ((hγ.2 i).1.contDiffAt hn).contMDiffAt
  refine (he.comp t hz).congr_of_eventuallyEq ?_
  filter_upwards [hn] with a ha
  exact (e.left_inv ha).symm

private theorem variation_time_in_normal_chart {F : ℂ → ℂ} {v : ℝ → ℂ} {s t : ℝ}
    (hF : ContDiffAt ℝ ∞ F (s • v t)) (hv : ContDiffAt ℝ ∞ v t) :
    let Z (p : ℝ × ℝ) := F (p.2 • v p.1)
    ContDiffAt ℝ ∞ Z (t, s) ∧
      variationTimeDerivative Z (t, s) = fderiv ℝ F (s • v t) (s • deriv v t) ∧
      variationTransverseDerivative Z (t, s) = fderiv ℝ F (s • v t) (v t) := by
  intro Z
  have hV : ContDiffAt ℝ ∞ (fun p : ℝ × ℝ => p.2 • v p.1) (t, s) :=
    contDiffAt_snd.smul (hv.comp (t, s) contDiffAt_fst)
  have hZ : ContDiffAt ℝ ∞ Z (t, s) := hF.comp (t, s) hV
  have ht := hasDerivAt_variationTime (Z := Z) (hZ.differentiableAt (by simp))
  have hs := hasDerivAt_variationTransverse (Z := Z) (hZ.differentiableAt (by simp))
  have hDF := (hF.differentiableAt (by simp)).hasFDerivAt
  have hdt : HasDerivAt (fun a : ℝ => s • v a) (s • deriv v t) t :=
    ((hv.differentiableAt (by simp)).hasDerivAt).const_smul s
  have hds : HasDerivAt (fun a : ℝ => a • v t) (v t) s := by
    simpa using (hasDerivAt_id' s).smul_const (v t)
  exact ⟨hZ, ht.unique (hDF.comp_hasDerivAt t hdt), hs.unique (hDF.comp_hasDerivAt s hds)⟩

private theorem variation_derivative_at_geodesic {γ : ℝ → X}
    (hγ : letI := g.charts; IsGeodesicCurve g.weight γ) (i : ℕ) {t : ℝ}
    (hi : letI := g.charts; γ t ∈ (g.atlas.chart i).source)
    {Z : ℝ × ℝ → ℂ}
    (hz : letI := g.charts; (fun a => Z (a, 1)) =ᶠ[𝓝 t] ((g.atlas.chart i) ∘ γ))
    (hZ : ∀ᶠ a in 𝓝 t, ContDiffAt ℝ ∞ Z (a, 1)) :
    letI := g.charts
    HasDerivAt (fun a => variationTimeDerivative Z (a, 1))
      (geodesicAcceleration g.weight i (Z (t, 1)) (variationTimeDerivative Z (t, 1))) t := by
  let _ := g.charts
  let e := g.atlas.chart i
  let V (a : ℝ) := fderiv ℝ (e ∘ γ) a 1
  have hVV : (fun a => variationTimeDerivative Z (a, 1)) =ᶠ[𝓝 t] V := by
    filter_upwards [hZ, eventually_eventually_nhds.mpr hz] with a ha he
    have h := hasDerivAt_variationTime (Z := Z) (ha.differentiableAt (by simp))
    have heq : (fun b => Z (b, 1)) =ᶠ[𝓝 a] (e ∘ γ) := he
    change variationTimeDerivative Z (a, 1) = fderiv ℝ (e ∘ γ) a 1
    rw [← heq.fderiv_eq, h.hasFDerivAt.fderiv, ContinuousLinearMap.toSpanSingleton_apply, one_smul]
  have hc : ContDiffAt ℝ ∞ (e ∘ γ) t :=
    ((hγ.2 i).1).contDiffAt ((e.open_source.preimage hγ.1).mem_nhds hi)
  have hv : DifferentiableAt ℝ V t :=
    ((hc.fderiv_right (m := 1) (by simp)).clm_apply contDiffAt_const).differentiableAt (by simp)
  have hode : fderiv ℝ V t 1 = geodesicAcceleration g.weight i (e (γ t)) (V t) :=
    (hγ.2 i).2 t hi
  have he : Z (t, 1) = e (γ t) := hz.self_of_nhds
  have heV : variationTimeDerivative Z (t, 1) = V t := hVV.self_of_nhds
  rw [he, heV, ← hode]
  exact hv.hasFDerivAt.hasDerivAt.congr_of_eventuallyEq hVV

set_option maxHeartbeats 2400000 in
-- The chart, its inverse, and the two-variable radial family use the same exp.
private theorem geodesic_squared_distance_convex
    {γ : ℝ → X} (hγ : letI := g.charts; IsGeodesicCurve g.weight γ) (o : X)
    {K ε t : ℝ} (hK : 0 < K) (hε : 0 < ε)
    (hκ : letI := g.charts; ∀ p : X, gaussianCurvature g.weight p ≤ K)
    (hi : letI := g.charts; ENNReal.ofReal ε ≤ globalInjectivityRadius g.weight)
    (hsmall : dist (γ t) o < min ε (Real.pi / (2 * Real.sqrt K))) :
    let f (a : ℝ) := dist (γ a) o ^ 2
    DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧ 0 ≤ deriv (deriv f) t := by
  let _ := g.charts
  let _ := g.analytic
  intro f
  let w := g.weight
  let i := chartIndex g.atlas (γ t)
  let e := g.atlas.chart i
  let E := exponential w o
  let F := e ∘ E
  have hdist := (lt_min_iff.mp hsmall).1
  have hlt := ((ENNReal.ofReal_lt_ofReal_iff hε).mpr hdist).trans_le hi
  obtain ⟨r, hr, hn⟩ := exists_original_normal_radius_gt w o hlt
  obtain ⟨W, B, hB, hEW, _, hBE, _⟩ := exists_original_normal_inverse w hn
  let v := B ∘ γ
  let Z (p : ℝ × ℝ) := F (p.2 • v p.1)
  let V (a : ℝ) := variationTimeDerivative Z (a, 1)
  let J (a : ℝ) := variationTransverseDerivative Z (a, 1)
  have hc : γ t ∈ e.source := chartIndex_mem _ _
  have hnear : ∀ᶠ a in 𝓝 t, γ a ∈ e.source ∧
      v a ∈ (tangentBall w o r : Set ℂ) ∧ E (v a) = γ a ∧
      Real.sqrt (pointWeight w o) * ‖v a‖ = dist (γ a) o := by
    have hD : Continuous (fun a => dist (γ a) o) := hγ.1.dist continuous_const
    filter_upwards [(e.open_source.preimage hγ.1).mem_nhds hc,
      hD.continuousAt (Iio_mem_nhds hr), hD.continuousAt (Iio_mem_nhds hdist)] with a ha h₁ h₂
    exact ⟨ha, normal_inverse_point g hBE h₁
      (((ENNReal.ofReal_lt_ofReal_iff hε).mpr h₂).trans_le hi)⟩
  have hnear' : ∀ᶠ a in 𝓝 t, ContDiffAt ℝ ∞ v a ∧ ContDiffAt ℝ ∞ Z (a, 1) ∧
      V a = fderiv ℝ F (v a) (deriv v a) ∧ J a = fderiv ℝ F (v a) (v a) := by
    filter_upwards [hnear] with a ha
    have haw : γ a ∈ W := ha.2.2.1 ▸ hEW ha.2.1
    have hv : ContDiffAt ℝ ∞ v a :=
      (((hB _ haw).contMDiffAt (W.isOpen.mem_nhds haw)).comp a
        (geodesic_contMDiff g hγ a)).contDiffAt
    have hF : ContDiffAt ℝ ∞ F ((1 : ℝ) • v a) := by
      rw [one_smul]
      exact contDiffAt_original_exponential_chart w hn i ha.2.1 (by
        change E (v a) ∈ e.source
        rw [ha.2.2.1]
        exact ha.1)
    refine ⟨hv, ?_⟩
    simpa only [one_smul] using variation_time_in_normal_chart hF hv
  have ht := hnear.self_of_nhds
  have ht' := hnear'.self_of_nhds
  have hz : (fun a => Z (a, 1)) =ᶠ[𝓝 t] (e ∘ γ) := by
    filter_upwards [hnear] with a ha
    simp only [Z, F, Function.comp_apply, one_smul, ha.2.2.1]
  have hODE := variation_derivative_at_geodesic g hγ i hc hz
    (hnear'.mono fun _ h => h.2.1)
  have hbound : Real.sqrt K * (Real.sqrt (pointWeight w o) * ‖v t‖) < Real.pi / 2 := by
    rw [ht.2.2.2]
    have h := (lt_div_iff₀ (by positivity : 0 < 2 * Real.sqrt K)).mp (lt_min_iff.mp hsmall).2
    linarith
  have hec : E (v t) ∈ e.source := by rw [ht.2.2.1]; exact hc
  obtain ⟨d, hd, hD⟩ := radial_energy_derivative g hK hκ hn i (v t) (deriv v t)
    ht.2.1 hbound hec
  have he : HasDerivAt (fun s => w.weight i (Z (t, s)) * ‖variationTimeDerivative Z (t, s)‖ ^ 2)
      d 1 := by
    refine hD.congr_of_eventuallyEq ?_
    have hE : ContinuousAt E (v t) :=
      ((contMDiffOn_original_exponential w hn).continuousOn _ ht.2.1).continuousAt
        ((tangentBall w o r).isOpen.mem_nhds ht.2.1)
    have hlim : Tendsto (fun s : ℝ => s • v t) (𝓝 1) (𝓝 (v t)) := by
      have h : Continuous (fun s : ℝ => s • v t) := continuous_id.smul continuous_const
      simpa only [one_smul] using h.tendsto (1 : ℝ)
    filter_upwards [hlim.eventually_mem ((tangentBall w o r).isOpen.mem_nhds ht.2.1),
      (hE.tendsto.comp hlim).eventually_mem (e.open_source.mem_nhds hec)] with s hs₁ hs₂
    have hs : ContDiffAt ℝ ∞ F (s • v t) :=
      contDiffAt_original_exponential_chart w hn i hs₁ hs₂
    have h := variation_time_in_normal_chart (t := t) (s := s) hs ht'.1
    change w.weight i (F (s • v t)) * ‖variationTimeDerivative Z (t, s)‖ ^ 2 = _
    rw [show variationTimeDerivative Z (t, s) = _ from h.2.1]
  have hez : Z (t, 1) = e (γ t) := hz.self_of_nhds
  have hzt : Z (t, 1) ∈ e.target := hez.symm ▸ e.map_source hc
  have hW : DifferentiableAt ℝ (w.weight i) (Z (t, 1)) :=
    ((g.smooth i _ hzt).contDiffAt (e.open_target.mem_nhds hzt)).differentiableAt (by simp)
  have hG := hasDerivAt_gauss_variation_of_energy w i ht'.2.1 hW
    (w.positive i _ hzt) hODE he
  have hF : (fun a => pointWeight w o * ‖v a‖ ^ 2) =ᶠ[𝓝 t] f := by
    filter_upwards [hnear] with a ha
    unfold f
    rw [← ha.2.2.2, mul_pow, Real.sq_sqrt (pointWeight_pos w o).le]
  have hdd : DifferentiableAt ℝ f t :=
    (ht'.1.norm_sq ℝ).differentiableAt (by simp) |>.const_mul (pointWeight w o)
      |>.congr_of_eventuallyEq hF.symm
  have hdiff : HasDerivAt (deriv f) d t := by
    have hG' := hG.const_mul 2
    rw [show 2 * (d / 2) = d by ring] at hG'
    refine hG'.congr_of_eventuallyEq ?_
    filter_upwards [hnear, hnear', hF.deriv] with a ha ha' hdf
    have hchart : E (v a) ∈ e.source := by rw [ha.2.2.1]; exact ha.1
    have hg := original_exponential_gauss_lemma w g.complete_geodesics g.smooth hn i (deriv v a)
      ha.2.1 hchart
    change w.weight i (F (v a)) *
      ⟪fderiv ℝ F (v a) (v a), fderiv ℝ F (v a) (deriv v a)⟫_ℝ =
      pointWeight w o * ⟪v a, deriv v a⟫_ℝ at hg
    change deriv f a = 2 * (w.weight i (Z (a, 1)) * ⟪V a, J a⟫_ℝ)
    have hv := (ha'.1.differentiableAt (by simp)).hasDerivAt.norm_sq.const_mul (pointWeight w o)
    rw [← hdf, hv.deriv, show Z (a, 1) = F (v a) by simp [Z], ha'.2.2.1,
      ha'.2.2.2, real_inner_comm (fderiv ℝ F (v a) (v a)) (fderiv ℝ F (v a) (deriv v a)), hg]
    ring
  exact ⟨hdd, hdiff.differentiableAt, hdiff.deriv.symm ▸ hd⟩

/-- Squared distance is convex along every constant-speed minimizing segment
contained in the open comparison ball of the original surface. -/
theorem actual_squared_distance_hessian_comparison : SquaredDistanceHessianComparison := by
  intro X g
  let _ := g.charts
  intro hconn K ε hK hε hκ hi o x y γ hγ hball f
  have part (t : ℝ) (ht : t ∈ Ioo (0 : ℝ) 1) :
      DifferentiableAt ℝ f t ∧ DifferentiableAt ℝ (deriv f) t ∧ 0 ≤ deriv (deriv f) t := by
    obtain ⟨σ, hσ, he⟩ := local_geodesic_extension g hconn hγ hε hi ht
    have hb := mem_ball.mp (hball (show t ∈ Icc (0 : ℝ) 1 from ⟨ht.1.le, ht.2.le⟩))
    rw [he.self_of_nhds] at hb
    obtain ⟨hd, hd', hnonneg⟩ := geodesic_squared_distance_convex g hσ o hK hε hκ hi hb
    have hF : f =ᶠ[𝓝 t] (fun a => dist (σ a) o ^ 2) := by
      filter_upwards [he] with a ha
      simp only [f, ha]
    exact ⟨hd.congr_of_eventuallyEq hF, hd'.congr_of_eventuallyEq hF.deriv,
      by rw [hF.deriv.deriv_eq]; exact hnonneg⟩
  exact ⟨fun t ht => (part t ht).1.differentiableWithinAt,
    fun t ht => (part t ht).2.1.differentiableWithinAt, fun t ht => (part t ht).2.2⟩

end WP.V5.Spectral.PlanarCutoffs

end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Set MeasureTheory
open scoped ENNReal
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀

namespace WP.V5.Spectral.PlanarCutoffs

set_option maxHeartbeats 3000000 in
-- Choose the mesh on the canonical sphere before passing to the angular integral.
open _root_.Classical in
/-- Existence of the actual mesh and the full probability comparison
for the assigned centers using only Bowditch and finite planar resistance.
No triangulation, incidence bound, or assignment is supplied by the caller. -/
theorem joint_cusp_mesh_count_of_bowditch
    (hBow : BowditchClosedSurfaceTriangulation)
    (hGGN : WP.V5.CuspOpening.PlanarResistanceCountComparison) :
    ∃ (A L : NNReal) (D : ℝ) (K : ℕ) (c B : ℝ),
      0 < A ∧ 0 < L ∧ 0 < D ∧ 0 < c ∧ 0 < B ∧
      ∀ (n : ℕ), 3 ≤ n → ∀ (hs : WP.Stable 0 n) (p : ∀ X, FilledWPSphere (W₀) hs X),
      ∃ T : ∀ X, ClosedSurfaceTriangulation (jointFilledSphere hs X (p X)) A L D,
      let _ (X : (G₀).Moduli 0 n (fun _ => 0)) : Fintype (T X).Vertex := (T X).vertexFinite
      ∃ atFace : ∀ X, Fin n → (T X).Face,
        (∀ X i, let C := ((W₀).typeData 0 n hs).sourceCusps X
          newPoint C.lift.group (sourceCuspEquiv C (C.labels i)) ∈
          range (realizedTriangleFace (T X).vertices (T X).homeomorph (atFace X i))) ∧
        ∀ u : ℝ, 1 ≤ u →
        let bad := fun X => resistanceFailureVertices (triangleOneSkeleton (T X).vertices) c u
        let rate := ENNReal.ofReal (c⁻¹ * resistanceFailureRate u)
        let cost := (n : ℝ≥0∞)⁻¹ * (((K : ℝ≥0∞) * rate) *
          ∫⁻ X, (Fintype.card (T X).Vertex : ℝ≥0∞) ∂wpProbability (G₀) 0 n)
        meanBadLabelFraction (wpProbability (G₀) 0 n) n
          (fun X i => (T X).vertices (atFace X i) 0 ∈ bad X) ≤ cost ∧
        cost ≤ ENNReal.ofReal (3 / ((A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)) *
          B * (K * c⁻¹) * resistanceFailureRate u) :=
  joint_cusp_mesh_count actual_normal_minimizing_segment_comparison
    actual_squared_distance_hessian_comparison hBow hGGN

end WP.V5.Spectral.PlanarCutoffs

end

/-! Geometric pre-smoothing for Appendix N.3 using the actual triangular
metric, the original graph and the physical cusp labels. -/

noncomputable section
set_option autoImplicit false
open Set Metric MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups

namespace WP.V5.Spectral.PlanarCutoffs
open WP.V5.Geometry.ConformalNormal.MetricConstruction
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.CuspAngularNorm WP.V5.Spectral.SourceCuspFilling WP.V5.Spectral.CuspRelative
open WP.V5.Geometry.ConformalNormal WP.V5.MeasuredGeometry
open WP.V5.Stage1.FermiCollar.ClassicalTargets

open private incidence_bound from Papers.WP.Proof.Local.JointCuspPacking

set_option maxHeartbeats 3600000 in
-- Graph energy, old support area and the original metric must all use the same mesh.
open _root_.Classical in
/-- The original pre-smoothing conclusion with only the normal comparison
and triangulation inputs. The ball-area, face-area and multiplicity
bounds follow from the actual admissible mesh. -/
theorem filled_presmoothing_from_mesh
    (hMin : NormalMinimizingSegmentComparison) (hHess : SquaredDistanceHessianComparison)
    (hBow : BowditchClosedSurfaceTriangulation) (R : ℝ) (hR : 0 ≤ R) :
    ActualFilledPresmoothingConclusion Classical.smooth_compact_metric_dictionary R := by
  obtain ⟨A, L, D, P, d, K, hA, hL, hD, hP, hmesh⟩ := filled_geometric_mesh hMin hHess hBow
  let a := (A : ℝ)⁻¹ ^ 2 * (Real.sqrt 3 / 4)
  let M := (L : ℝ) ^ 2 * (Real.sqrt 3 / 4)
  let dv := 2 ^ (d + 1)
  have ha : 0 < a := by unfold a; positivity
  have hM : 0 < M := by unfold M; positivity
  obtain ⟨R₀, hR₀, hgraph⟩ := filled_cusp_graph_ball R hR
  obtain ⟨b, _, hball⟩ := triangulated_ball_bound A L hA hL (R₀ + D) (by positivity)
  let m := ⌈b / a⌉₊
  have hcap : ENNReal.ofReal b ≤ (m : ℝ≥0∞) * ENNReal.ofReal a := by
    have h : b ≤ (m : ℝ) * a := (div_le_iff₀ ha).mp (Nat.le_ceil _)
    exact (ENNReal.ofReal_le_ofReal h).trans_eq
      (by rw [ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast])
  refine ⟨A, L, D, P, d, K, hA, hL, hD, hP, ?_⟩
  intro c hc
  let z := 4 * ((3 * m : ℕ) : ℝ) / c + 1
  let E := (2 * (A : ℝ) ^ 2 * M / (Real.sqrt 3 / 4)) * (Real.sqrt 3 / 3) * (4 / c)
  let Q := (dv : ℝ) * (M + K * capCircumference) / c
  have hz : 0 < z := by unfold z; positivity
  have hE : 0 < E := by unfold E; positivity
  have hQ : 0 ≤ Q := by unfold Q; positivity [capCircumference_pos]
  refine ⟨Real.exp z, E, Q, Real.one_lt_exp_iff.mpr hz, hE, hQ, ?_⟩
  intro Γ n C
  let _ := C.discrete
  let _ := C.free
  let _ : MeasurableSpace (FilledPoint C.lift.group) := borel _
  let _ : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩
  intro root
  let X := sourcePointed C root
  let _ : MetricSpace X := X.metric
  let _ : MeasurableSpace X := borel _
  let _ : BorelSpace X := ⟨rfl⟩
  obtain ⟨T, hseg, hdeg, hsize, hcusp, atFace, hat, hmult⟩ := hmesh Γ n C root
  let _ := T.vertexFinite
  let _ := T.faceFinite
  let f := realizedTriangleFace T.vertices T.homeomorph
  let G := triangleOneSkeleton T.vertices
  let assign (i : Fin n) := T.vertices (atFace i) 0
  let face (i : T.Face) := range (f i)
  let cell (i : T.Face) := f i '' referenceTriangleInterior
  let μ := areaMeasure (actualWeight C)
  let g := sourceGeometry C root
  have hclosed (i : T.Face) : IsClosed (face i) :=
    realized_triangle_face_closed T.vertices T.homeomorph i
  have hcover : (⋃ i, face i) = univ := realized_triangle_faces_cover T.vertices T.homeomorph
  have hopen (i : T.Face) : IsOpen (cell i) :=
    realized_triangle_interior_open T.vertices T.homeomorph T.vertexDistinct T.faceDistinct i
  have hdis : Pairwise (fun i j => Disjoint (cell i) (cell j)) :=
    realized_triangle_interiors_disjoint T.vertices T.homeomorph T.vertexDistinct T.faceDistinct
  have hsub (i) : cell i ⊆ face i := image_subset_range _ _
  have hmass (i) : ENNReal.ofReal a ≤ μ (cell i) := T.faceMass_lower g hA hL i
  have hh (i : T.Face) (S : Set referenceTriangle) (hS : MeasurableSet S) :=
    (actual_bilipschitz_face_area X g (f i) A L hA hL (T.inverseDist i)
      (T.forwardDist i) S hS).2
  have hupper (i : T.Face) : μ (face i) ≤ ENNReal.ofReal M := by
    have h := hh i univ MeasurableSet.univ
    have hv : Subtype.val '' (univ : Set referenceTriangle) = referenceTriangle := by
      ext
      simp
    rw [hv, reference_triangle_area, ← ENNReal.ofReal_mul (by positivity), image_univ] at h
    exact h
  have hae : ∀ᵐ q ∂μ, ∃ i, q ∈ cell i := realized_triangle_interiors_ae μ
    T.vertices T.homeomorph (ENNReal.ofReal ((L : ℝ) ^ 2))
    (fun i => hh i _ reference_triangle_interior_open.isClosed_compl.measurableSet)
  have hd (i : T.Face) (x : X) (hx : x ∈ face i) (y : X) (hy : y ∈ face i) :
      dist x y ≤ D := by
    obtain ⟨p, rfl⟩ := hx
    obtain ⟨q, rfl⟩ := hy
    exact T.diameterLe i p q
  have hs (x y : X) : ∃ γ : ℝ → X, Continuous γ ∧ γ 0 = x ∧ γ 1 = y ∧
      ∀ s ∈ Icc (0 : ℝ) 1, ∀ t ∈ Icc (0 : ℝ) 1, dist (γ s) (γ t) ≤ dist x y * |s - t| := by
    obtain ⟨γ, hγ, h0, h1, hdist⟩ := hseg x y
    exact ⟨γ, hγ, h0, h1, fun s hs t ht => (hdist s hs t ht).le⟩
  refine ⟨T, hsize, fun v => (hdeg v).trans (by omega), assign, hmult, ?_⟩
  intro j u hu B hB hRes
  let S := {q : OrbitSurface C.lift.group | infDist q (closure
    (cuspRegion C.lift.group normInnerCut (C.atlas.generator (C.labels j)))) ≤ R}
  have hplateau (q : OrbitSurface C.lift.group) (hq : q ∈ S) :
      ∃ (i : T.Face) (p : referenceTriangle), f i p = oldPoint C.lift.group q ∧
        ∀ l : Fin 3, G.edist (assign j) (T.vertices i l) ≤ (3 * m : ℕ) := by
    have hq' : oldPoint C.lift.group q ∈ ⋃ i, face i := hcover.symm ▸ mem_univ _
    obtain ⟨i, p, hp⟩ := mem_iUnion.mp hq'
    let o := newPoint C.lift.group (sourceCuspEquiv C (C.labels j))
    refine ⟨i, p, hp, ?_⟩
    exact hgraph C (C.labels j) G face cell T.vertices hclosed
      (triangle_one_skeleton_adj _ T.vertexDistinct)
      (fun _ _ h => realized_triangles_intersect_at_common_vertex T.vertices T.homeomorph h)
      hsub (fun i => (hopen i).measurableSet) hdis (fun x => hcover.symm ▸ mem_univ x)
      hs a D ha hmass hd m ((hball X g D T hseg o).trans hcap)
      (atFace j) (hat j) 0 q hq i ⟨p, hp⟩
  have hlog := Real.log_le_log (Real.exp_pos z) hu
  rw [Real.log_exp] at hlog
  have hbudget : 4 * ((3 * m : ℕ) : ℝ) ≤ c * Real.log u := by
    have h : 4 * ((3 * m : ℕ) : ℝ) / c ≤ Real.log u := by unfold z at hlog; linarith
    exact ((div_le_iff₀ hc).mp h).trans_eq (mul_comm _ _)
  exact resistance_good_vertex_original_cutoff_of_log_budget C root G (assign j)
    T.vertices (3 * m) dv K (triangle_edge_in_one_skeleton _ T.vertexDistinct)
    (fun e _ => (triangle_edge_occurrences_le_faces _ T.vertexDistinct e).trans
      (T.edgeFaceCount e)) (incidence_bound T hdeg) f hclosed hcover
    (fun _ _ _ _ h => realized_triangles_match_barycentric T.vertices T.homeomorph h)
    A T.inverseDist hs cell hopen hsub hae M c hM.le hc hupper hcusp S hplateau
    u (hz.trans_le hlog) hbudget B hB hRes


/-- Pre-smoothing with all intrinsic metric, normal and packing
comparisons discharged. The remaining input is the triangulation theorem. -/
theorem filled_presmoothing_of_bowditch (hBow : BowditchClosedSurfaceTriangulation)
    (R : ℝ) (hR : 0 ≤ R) :
    ActualFilledPresmoothingConclusion Classical.smooth_compact_metric_dictionary R :=
  filled_presmoothing_from_mesh actual_normal_minimizing_segment_comparison
    actual_squared_distance_hessian_comparison hBow R hR

end WP.V5.Spectral.PlanarCutoffs

end

noncomputable section
set_option autoImplicit false
set_option quotPrecheck false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open WP WP.External WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
open WP.V5.Local WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.GenuineChildCut WP.External.HyperbolicPacking
open WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ActualFilledNormal WP.V5.MeasuredGeometry
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
local notation "G₀" => Cutting.commonGeometry Sparse.Cubic.geometric_higher
local notation "I₀" => (G₀).toIntersectionRealization
local notation "h₀" => actual_joint_cohomological_comparison
local notation "W₀" => actualCanonicalPositiveWPSource I₀ h₀
local notation "J₀" => (exists_actual_canonical_positive_WP_bordered_slices I₀ h₀).choose

local notation "T₀" => actualCanonicalWPMulticurveTopology I₀ h₀
local notation "μ₀" => actual_canonical_WP_mirzakhaniIntegration I₀ h₀
namespace WP.V5.CuspOpening

open WP.V5.Spectral.PlanarCutoffs
open WP.V5.Spectral.CuspAngularNorm
open WP.Geometry.HyperbolicModel WP.Geometry.HyperbolicCusps

open WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar WP.V5.Stage1.FermiCollar.ClassicalTargets
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Spectral.SourceCuspFilling
open Metric

set_option maxHeartbeats 5200000 in
-- The intrinsic angular event and measured sphere source are reduced simultaneously.
open _root_.Classical in
/-- The intrinsic original fixed cusp estimate, with the area and incidence
bounds obtained from the same triangular mesh used in the interpolation.
Only the triangulation, heat and finite planar
resistance comparison are supplied. -/
theorem joint_cusp_failure_probability_from_mesh
    (hBow : BowditchClosedSurfaceTriangulation)
    (hHeat : ClassicalHyperbolicHeatTimeOne)
    (hResistance : PlanarResistanceCountComparison) :
    ∃ (M : NNReal) (u₀ E Q C₀ : ℝ), 1 < u₀ ∧ 0 < E ∧ 0 ≤ Q ∧ 0 < C₀ ∧
      ∀ (N : ℕ), 1 ≤ N → ∀ (hs : WP.Stable 0 (N + 2)) (j : Fin (N + 2)) (u : ℝ), u₀ ≤ u →
    let μ := wpProbability (G₀) 0 (N + 2)
    let bad := {X : (G₀).Moduli 0 (N + 2) (fun _ => 0) |
      let C := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
      let _ := C.discrete
      let _ := C.free
      ¬HasOriginalCuspCutoff C.lift.group (C.atlas.generator (C.labels j)) M
        (ENNReal.ofReal (Q * u)) (ENNReal.ofReal (E / Real.log u))}
    NullMeasurableSet bad μ ∧
    ∃ B : Set ((G₀).Moduli 0 (N + 2) (fun _ => 0)), MeasurableSet B ∧ bad ⊆ B ∧
      μ bad = μ B ∧ μ B ≤ ENNReal.ofReal (C₀ * resistanceFailureRate u) := by
  obtain ⟨κ, k, hbase, hiso, hmk, hdens, hsym, hdiag, hheat⟩ := hHeat
  let α : ℝ := 1 / 8
  have hα₀ : 0 < α := by norm_num [α]
  have hα : α < 1 / 2 := by norm_num [α]
  obtain ⟨R, hR, M, hsmooth⟩ := old_quotient_heat_output_smoothed_cutoff κ hbase hiso
    k hmk hdens hsym hdiag α hα₀ hα
  obtain ⟨A, L, D, P, dv, dc, _, _, _, hP, htri⟩ :=
    filled_presmoothing_of_bowditch hBow R hR.le
  obtain ⟨c, hc, hcount⟩ := hResistance (2 * dv)
  obtain ⟨u₀, E, Q, hu₀, hE, hQ, hgood⟩ := htri c hc
  obtain ⟨C₀, hC, hmean⟩ := original_wp_bad_cusp_mean_bound W₀ T₀ μ₀ J₀ dc P c hP hc
  let d := (1 - 2 * α)⁻¹ ^ 2
  have hd : 0 < d := by norm_num [d, α]
  refine ⟨M, u₀, d * E, α⁻¹ * Q, C₀, hu₀, mul_pos hd hE,
    mul_nonneg (inv_nonneg.mpr hα₀.le) hQ, hC, ?_⟩
  intro N hN hs j u hu μ bad
  let a := ENNReal.ofReal (α⁻¹ * Q * u)
  let b := ENNReal.ofReal (d * E / Real.log u)
  obtain ⟨hm, he, B, hB, hsub, hmass⟩ := joint_cusp_failure_eq_uniform N hs j M a b
  refine ⟨hm, B, hB, hsub, hmass.symm, (hmass.trans he).le.trans ?_⟩
  let Ω := (G₀).Moduli 0 (N + 2) (fun _ => 0)
  let C (X : Ω) := ((W₀).typeData 0 (N + 2) hs).sourceCusps X
  let _ (X : Ω) := (C X).discrete
  let _ (X : Ω) := (C X).free
  let root (X : Ω) : FilledPoint (C X).lift.group :=
    oldPoint (C X).lift.group (OrbitSurface.projection (C X).lift.group UpperHalfPlane.I)
  let S (X : Ω) := sourcePointed (C X) (root X)
  let mesh (X : Ω) : ClosedSurfaceTriangulation (S X) A L D :=
    (hgood _ _ (C X) (root X)).choose
  have hspec (X : Ω) := (hgood _ _ (C X) (root X)).choose_spec
  let V (X : Ω) := (mesh X).Vertex
  let _ (X : Ω) : Fintype (V X) := (mesh X).vertexFinite
  let graph (X : Ω) := triangleOneSkeleton (mesh X).vertices
  let assign (X : Ω) : Fin (N + 2) → V X := (hspec X).2.2.choose
  let fail (X : Ω) (i : Fin (N + 2)) := ¬HasOriginalCuspCutoff (C X).lift.group
    ((C X).atlas.generator ((C X).labels i)) M a b
  refine hmean (N + 2) (by omega) hs u (hu₀.le.trans hu) V graph assign fail
    (fun X => (hspec X).1) ?_ (fun X => (hspec X).2.2.choose_spec.1) ?_
  · intro X
    have hS : Nonempty (S X ≃ₜ WP.Topology.StandardOrientable.model 0 0) :=
      wp_filled_sphere WP.Topology.PlanarCaps.actual_closed_planar_boundary_capping
        W₀ (N + 2) hs X
    exact hcount (V X) (graph X) (spherical_triangulation_planar (S X) A L D (mesh X) hS)
      (hspec X).2.1 u (hu₀.le.trans hu)
  intro X i hbad
  by_contra hnot
  have hex : ∃ B : Finset (V X), (B.card : ℝ) ≤ c⁻¹ * u ∧
      ENNReal.ofReal (c * Real.log u) ≤ effectiveResistance (graph X) (assign X i) B := by
    by_contra h
    exact hnot (Finset.mem_filter.mpr ⟨Finset.mem_univ _, h⟩)
  obtain ⟨B', hcard, hres⟩ := hex
  obtain ⟨f, hf, hrange, hplateau, hl2, henergy, harea⟩ :=
    (hspec X).2.2.choose_spec.2 i u hu B' hcard hres
  let U := closure (cuspRegion (C X).lift.group normInnerCut
    ((C X).atlas.generator ((C X).labels i)))
  have hball (q : OrbitSurface (C X).lift.group) (hq : q ∈ U)
      (y : OrbitSurface (C X).lift.group) (hy : y ∈ ball q R) : f y = 1 :=
    hplateau y ((infDist_le_dist_of_mem hq).trans (mem_ball.mp hy).le)
  obtain ⟨hU, hvar, hcontract⟩ := hheat (C X).lift.group f hf.measurable hrange hl2
    (henergy.trans_lt ENNReal.ofReal_lt_top)
  obtain ⟨φ, hlip, hφ, hone, hen, haf⟩ :=
    hsmooth (C X).lift.group U f hf.measurable hrange hball hU hvar hcontract
  apply hbad
  refine ⟨φ, hlip, hφ, hone, ?_, ?_⟩
  · refine haf.trans ((mul_le_mul' le_rfl harea).trans_eq ?_)
    unfold a
    rw [← ENNReal.ofReal_inv_of_pos hα₀, ← ENNReal.ofReal_mul (inv_nonneg.mpr hα₀.le),
      mul_assoc]
  · refine hen.trans ((mul_le_mul' le_rfl henergy).trans_eq ?_)
    unfold b
    rw [← ENNReal.ofReal_mul hd.le]
    congr 1
    ring

end WP.V5.CuspOpening
