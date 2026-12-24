import Papers.WP.Proof.Analysis.Painleve.Borel.BorelLocalGeometry

/-! Exact local Volterra normalization for the same H throughout the original
slit neighborhood, obtained by analytic identity and actual path primitives. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory Filter
open scoped Topology
open WP.External.PainleveAnalytic

lemma nativeBorelEndpoint_eq_shiftedConvolution (p : ℂ) :
    complexSegmentIntegral (fun s => slitBorelH (p - s) * slitBorelH s) (1 / 2) p =
      segmentConvolution slitBorelH (fun s => slitBorelH ((1 / 2 : ℂ) + s)) (p - 1 / 2) := by
  rw [segmentConvolution_eq_segmentIntegral]
  unfold complexSegmentIntegral
  simp only [sub_zero, zero_add]
  congr 1
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  rw [show p - ((1 / 2 : ℂ) + (t : ℂ) * (p - 1 / 2)) =
      p - 1 / 2 - (t : ℂ) * (p - 1 / 2) by ring]

lemma nativeBorelEndpoint_analytic :
    AnalyticOnNhd ℂ (fun p => complexSegmentIntegral
      (fun s => slitBorelH (p - s) * slitBorelH s) (1 / 2) p)
      (ball (1 : ℂ) (1 / 4) ∩ borelSlit) := by
  have hconv := segmentConvolution_analyticOnNhd_of_open_starConvex nativeBorelShiftDomain_open
    nativeBorelShiftDomain_starConvex (slitBorelH_analytic.mono inter_subset_left)
    (show AnalyticOnNhd ℂ (fun s => slitBorelH ((1 / 2 : ℂ) + s)) nativeBorelShiftDomain from
      fun s hs => (slitBorelH_analytic _ hs.2).comp (analyticAt_const.add analyticAt_id))
  intro p hp
  have hm : p - 1 / 2 ∈ nativeBorelShiftDomain := by
    constructor
    · exact unit_ball_subset_borelSlit (by simpa only [mem_ball, dist_zero_right] using
        (half_offset_norm_lt_one (by simpa only [mem_ball, dist_eq_norm] using hp.1)))
    · simpa only [mem_preimage, add_sub_cancel] using hp.2
  have hh := (hconv _ hm).comp (f := fun z : ℂ => z - 1 / 2) (analyticAt_id.sub analyticAt_const)
  simpa only [nativeBorelEndpoint_eq_shiftedConvolution, Function.comp_def] using hh

/-- The actual quadratic convolution is localized on both sides of the slit,
not merely on the real interval below its first singularity. -/
theorem slitBorelH_convolution_localize_on_slit {p : ℂ}
    (hp : p ∈ borelSlit) (hne : ‖p - 1‖ < (1 / 4 : ℝ)) :
    segmentConvolution slitBorelH slitBorelH p =
      2 * complexSegmentIntegral (fun s => slitBorelH (p - s) * slitBorelH s) (1 / 2) p +
        nativeBorelCentralTerm p := by
  let U : Set ℂ := ball (1 : ℂ) (1 / 4) ∩ borelSlit
  have hL : AnalyticOnNhd ℂ (segmentConvolution slitBorelH slitBorelH) U :=
    (segmentConvolution_analyticOnNhd_of_open_starConvex borelSlit_open borelSlit_starConvex_zero
      slitBorelH_analytic slitBorelH_analytic).mono inter_subset_right
  have hR : AnalyticOnNhd ℂ (fun p =>
      2 * complexSegmentIntegral (fun s => slitBorelH (p - s) * slitBorelH s) (1 / 2) p +
        nativeBorelCentralTerm p) U :=
    (analyticOnNhd_const.mul nativeBorelEndpoint_analytic).add
      (nativeBorelCentralTerm_analytic.mono inter_subset_left)
  have hbase : (7 / 8 : ℂ) ∈ U := by
    constructor
    · norm_num [mem_ball, dist_eq_norm, show (7 / 8 : ℂ) - 1 = -1 / 8 by norm_num, norm_div]
    · right; norm_num
  have he : (segmentConvolution slitBorelH slitBorelH) =ᶠ[𝓝 (7 / 8 : ℂ)]
      (fun p => 2 * complexSegmentIntegral
        (fun s => slitBorelH (p - s) * slitBorelH s) (1 / 2) p + nativeBorelCentralTerm p) := by
    have hunit : (7 / 8 : ℂ) ∈ ball (0 : ℂ) 1 := by norm_num [mem_ball, dist_zero_right, norm_div]
    filter_upwards [isOpen_ball.mem_nhds hunit, isOpen_ball.mem_nhds hbase.1] with z hz hz'
    exact slitBorelH_convolution_localize (by simpa using hz)
      (by simpa only [mem_ball, dist_eq_norm] using hz')
  exact (hL.eqOn_of_preconnected_of_eventuallyEq hR nativeBorelLocalDomain_preconnected hbase he)
    ⟨by simpa only [mem_ball, dist_eq_norm] using hne, hp⟩

/-- The original native Borel equation is now an actual linear Volterra
relation near p=1 with a holomorphic forcing across that point. The separate
regular-singular fixed-point argument is still needed for `CCHData.local_form`. -/
theorem slitBorelH_localVolterra_on_slit {p : ℂ}
    (hp : p ∈ borelSlit) (hne : ‖p - 1‖ < (1 / 4 : ℝ)) :
    (p ^ 2 - 1) * slitBorelH p = nativeBorelLocalForcing p +
      complexSegmentIntegral (fun s => (s + slitBorelH (p - s)) * slitBorelH s)
        (1 / 2) p := by
  let U : Set ℂ := borelSlit ∩ ball p 1
  have ha : (1 / 2 : ℂ) ∈ U := by
    constructor
    · right; norm_num
    · simpa only [mem_ball, dist_eq_norm, norm_sub_rev] using half_offset_norm_lt_one hne
  have hpU : p ∈ U := ⟨hp, by simp⟩
  have hstar : StarConvex ℝ (1 / 2 : ℂ) U :=
    (show StarConvex ℝ (1 / 2 : ℂ) borelSlit from
      by simpa using borelSlit_starConvex_real (x := 1 / 2) (by norm_num)).inter
      ((convex_ball p 1).starConvex ha.2)
  obtain ⟨V, hV, hcv, haV, hpV, hsub⟩ :=
    exists_convex_path_patch (borelSlit_open.inter isOpen_ball) (hstar.segment_subset hpU)
  have hS : V ⊆ borelSlit := hsub.trans inter_subset_left
  have hH : AnalyticOnNhd ℂ slitBorelH V := slitBorelH_analytic.mono hS
  have href : AnalyticOnNhd ℂ (fun s => slitBorelH (p - s)) V := by
    intro s hs
    have hm : p - s ∈ ball (0 : ℂ) 1 := by
      simpa only [mem_ball, dist_zero_right, dist_eq_norm, norm_sub_rev, sub_zero] using (hsub hs).2
    exact (slitBorelH_analytic _ (unit_ball_subset_borelSlit hm)).comp
      (analyticAt_const.sub analyticAt_id)
  let P : ℂ → ℂ := fun z => z ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * slitBorelH ((t : ℂ) * z))
  have hP := complexSegmentIntegral_eq_sub_of_primitive hcv
    (analyticOnNhd_id.mul hH).continuousOn
    (fun z hz => slitBorelH_weightedPrimitive_hasDerivAt (hS hz)) haV hpV
  have hadd := complexSegmentIntegral_add hcv (analyticOnNhd_id.mul hH).continuousOn
    (href.mul hH).continuousOn haV hpV
  have he : (fun s : ℂ => s * slitBorelH s + slitBorelH (p - s) * slitBorelH s) =
      (fun s => (s + slitBorelH (p - s)) * slitBorelH s) := by funext s; ring
  rw [he] at hadd
  have hmain : (p ^ 2 - 1) * slitBorelH p =
      (196 / 1875 : ℂ) * p ^ 3 + P p +
        (1 / 2 : ℂ) * segmentConvolution slitBorelH slitBorelH p := by
    rw [slitBorelH_nativeVolterra_equation hp]
    unfold nativeVolterraRhs P
    rw [← mul_assoc, mul_inv_cancel₀ (slit_denominator_ne_zero hp), one_mul]
  have haP : P (1 / 2) = complexSegmentIntegral (fun s => s * slitBorelH s) 0 (1 / 2) :=
    weightedPrimitive_eq_segmentIntegral slitBorelH (1 / 2)
  change complexSegmentIntegral (fun s => s * slitBorelH s) (1 / 2) p = P p - P (1 / 2) at hP
  rw [slitBorelH_convolution_localize_on_slit hp hne] at hmain
  unfold nativeBorelLocalForcing
  linear_combination hmain - hP + haP - hadd

end WP.Analysis.PainleveBorel
