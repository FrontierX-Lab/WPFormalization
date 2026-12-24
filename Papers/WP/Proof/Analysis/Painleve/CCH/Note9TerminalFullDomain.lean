import Papers.WP.Proof.Analysis.Painleve.CCH.NativeNote9GraphComparison

/-! The terminal radius-six circle alone, on the original full upper parameter disk. -/
noncomputable section
namespace WP.Analysis.PainleveNote9FullDomain
open Complex Set Filter Metric PainleveNativeElliptic PainleveNativeLowerContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveNativeContourVariation
open scoped Topology

def note9FullDomain : Set ℂ := {s | 0 < s.im ∧ ‖s‖ < 21 / 4}

lemma note9FullDomain_open : IsOpen note9FullDomain := by
  have hh := (isOpen_lt (continuous_const (y := (0 : ℝ))) Complex.continuous_im).inter
    (isOpen_ball : IsOpen (ball (0 : ℂ) (21 / 4)))
  convert hh using 1
  ext s
  simp only [note9FullDomain, mem_inter_iff, mem_ofPred_eq, mem_ball, dist_zero_right]

lemma note9FullDomain_convex : Convex ℝ note9FullDomain := by
  have hh : Convex ℝ {s : ℂ | 0 < s.im} :=
    (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
  have hb : Convex ℝ {s : ℂ | ‖s‖ < 21 / 4} := by
    simpa only [ball, dist_zero_right] using convex_ball (0 : ℂ) (21 / 4)
  exact hh.inter hb

lemma note9Small_subset_full : lowerContourDomain ⊆ note9FullDomain := by
  intro s hs
  exact ⟨hs.1, by linarith [hs.2]⟩

lemma note9Full_base_mem : (I / 12 : ℂ) ∈ lowerContourDomain := by
  norm_num [lowerContourDomain, norm_div]

lemma terminal_arc_formula (p : ℝ) : expandedArc 1 p = 6 * lowerArcPhase (p : ℂ) := by
  norm_num [expandedArc, expandedCenter, expandedRadius, expandedA, expandedB, contourWeight_one]

lemma terminal_arc_norm (p : ℝ) : ‖expandedArc 1 p‖ = 6 := by
  rw [terminal_arc_formula, norm_mul, lowerArcPhase_real_norm]
  norm_num

lemma terminal_cubic_norm_lower (p : ℝ) :
    (36 : ℝ) ≤ ‖nativeCubic (expandedArc 1 p) 0‖ := by
  have he (u : ℂ) : nativeCubic u 0 = u ^ 2 * (u + 3) / 3 := by
    unfold nativeCubic
    ring
  have hn := norm_sub_norm_le (expandedArc 1 p) (-3 : ℂ)
  rw [norm_neg, Complex.norm_ofNat, terminal_arc_norm, sub_neg_eq_add] at hn
  rw [he, norm_div, norm_mul, norm_pow, terminal_arc_norm]
  norm_num only [Complex.norm_ofNat]
  linarith

lemma terminal_ratio_lower {s : ℂ} (hs : s ∈ note9FullDomain) (p : ℝ) :
    (41 / 48 : ℝ) < (expandedRatio s 1 p).re := by
  have hd := terminal_cubic_norm_lower p
  have hn : ‖s / nativeCubic (expandedArc 1 p) 0‖ < (7 / 48 : ℝ) := by
    rw [norm_div]
    apply (div_lt_iff₀ (lt_of_lt_of_le (by norm_num) hd)).mpr
    nlinarith [hs.2]
  have hr := (abs_le.mp (abs_re_le_norm (s / nativeCubic (expandedArc 1 p) 0))).1
  have he : expandedRatio s 1 p = 1 + s / nativeCubic (expandedArc 1 p) 0 := by
    unfold expandedRatio
    have hp : nativeCubic (expandedArc 1 p) s =
        nativeCubic (expandedArc 1 p) 0 + s := by unfold nativeCubic; ring
    rw [hp, add_div, div_self (expanded_cubic_ne_zero 1 p)]
  rw [he]
  simp only [Complex.add_re, Complex.one_re]
  linarith

lemma terminal_root_ne_zero {s : ℂ} (hs : s ∈ note9FullDomain) (p : ℝ) :
    expandedArcRoot s 1 p ≠ 0 := by
  intro he
  have hsq := expandedArcRoot_square s 1 p
  rw [he, zero_pow (by norm_num)] at hsq
  have hp : nativeCubic (expandedArc 1 p) 0 = -s := by
    unfold nativeCubic at hsq ⊢
    linear_combination -hsq
  have hn := terminal_cubic_norm_lower p
  rw [hp, norm_neg] at hn
  linarith [hs.2]

lemma terminal_root_parameter_analytic {s : ℂ} (hs : s ∈ note9FullDomain) (p : ℝ) :
    AnalyticAt ℂ (fun q => expandedArcRoot q 1 p) s := by
  have hq : AnalyticAt ℂ (fun q => expandedRatio q 1 p) s := by
    unfold expandedRatio nativeCubic
    fun_prop
  exact analyticAt_const.mul
    ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _
      (Or.inl (by linarith [terminal_ratio_lower hs p]))).comp hq)

lemma terminal_line_parameter_analytic {s : ℂ} (hs : 0 < s.im) (p : ℝ) :
    AnalyticAt ℂ (fun q => expandedLineRoot q 1 p) s := by
  have hq : AnalyticAt ℂ (fun q => nativeCubic (expandedLine 1 p) q) s := by
    unfold nativeCubic
    fun_prop
  have hi : 0 < (nativeCubic (expandedLine 1 p) s).im := by
    rw [expandedLine_cubic_im]
    exact hs
  exact ((differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ (Or.inr hi.ne')).comp hq).neg

/-- The actual old endpoint glues extend by analytic identity from the proved original small U. -/
lemma terminal_root_glue {s : ℂ} (hs : s ∈ note9FullDomain) :
    expandedLineRoot s 1 1 = expandedArcRoot s 1 0 ∧
      expandedArcRoot s 1 1 = expandedLineRoot s 1 0 := by
  have hbase := note9Small_subset_full note9Full_base_mem
  have he1 : (fun q => expandedLineRoot q 1 1) =ᶠ[𝓝 (I / 12 : ℂ)]
      fun q => expandedArcRoot q 1 0 := by
    filter_upwards [lowerContourDomain_open.mem_nhds note9Full_base_mem] with q hq
    exact expanded_join hq 1
  have he0 : (fun q => expandedArcRoot q 1 1) =ᶠ[𝓝 (I / 12 : ℂ)]
      fun q => expandedLineRoot q 1 0 := by
    filter_upwards [lowerContourDomain_open.mem_nhds note9Full_base_mem] with q hq
    exact expanded_closed hq 1
  have hL1 : AnalyticOnNhd ℂ (fun q => expandedLineRoot q 1 1) note9FullDomain :=
    fun _ hq => terminal_line_parameter_analytic hq.1 1
  have hL0 : AnalyticOnNhd ℂ (fun q => expandedLineRoot q 1 0) note9FullDomain :=
    fun _ hq => terminal_line_parameter_analytic hq.1 0
  have hR0 : AnalyticOnNhd ℂ (fun q => expandedArcRoot q 1 0) note9FullDomain :=
    fun _ hq => terminal_root_parameter_analytic hq 0
  have hR1 : AnalyticOnNhd ℂ (fun q => expandedArcRoot q 1 1) note9FullDomain :=
    fun _ hq => terminal_root_parameter_analytic hq 1
  exact ⟨hL1.eqOn_of_preconnected_of_eventuallyEq hR0
    note9FullDomain_convex.isPreconnected hbase he1 hs,
    hR1.eqOn_of_preconnected_of_eventuallyEq hL0
      note9FullDomain_convex.isPreconnected hbase he0 hs⟩

end WP.Analysis.PainleveNote9FullDomain
