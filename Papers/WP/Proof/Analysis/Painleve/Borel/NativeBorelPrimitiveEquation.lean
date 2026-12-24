import Papers.WP.Proof.Analysis.Painleve.Borel.ComplexSegmentCalculus

/-! A genuine primitive of the same Borel function and the integrated
regular-singular equation, including its exact indicial coefficient. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Metric MeasureTheory
open WP.External.PainleveAnalytic

/-- The actual primitive based at 1/2; this is not an assumed local expansion. -/
def nativeBorelPrimitiveQ (p : ℂ) : ℂ := complexSegmentIntegral slitBorelH (1 / 2) p

lemma nativeBorelPrimitiveQ_anchor : nativeBorelPrimitiveQ (1 / 2) = 0 := by
  simp only [nativeBorelPrimitiveQ, complexSegmentIntegral, sub_self, zero_mul]

lemma nativeBorelPrimitiveQ_hasDerivAt {p : ℂ} (hp : p ∈ borelSlit) :
    HasDerivAt nativeBorelPrimitiveQ (slitBorelH p) p := by
  exact complexSegmentIntegral_hasDerivAt borelSlit_open
    (by simpa using borelSlit_starConvex_real (x := 1 / 2) (by norm_num)) slitBorelH_analytic hp

lemma nativeBorelPrimitiveQ_deriv {p : ℂ} (hp : p ∈ borelSlit) :
    deriv nativeBorelPrimitiveQ p = slitBorelH p := (nativeBorelPrimitiveQ_hasDerivAt hp).deriv

lemma nativeBorelPrimitiveQ_analytic : AnalyticOnNhd ℂ nativeBorelPrimitiveQ borelSlit := by
  apply DifferentiableOn.analyticOnNhd _ borelSlit_open
  exact fun p hp => (nativeBorelPrimitiveQ_hasDerivAt hp).differentiableAt.differentiableWithinAt

/-- Integration by parts turns the original equation into an exact linear
Volterra equation for its genuine primitive, with the coefficient 1/2 at the
regular singular point after the change z=1-p. -/
theorem nativeBorelPrimitiveQ_equation {p : ℂ}
    (hp : p ∈ borelSlit) (hne : ‖p - 1‖ < (1 / 4 : ℝ)) :
    (p ^ 2 - 1) * deriv nativeBorelPrimitiveQ p - p * nativeBorelPrimitiveQ p =
      nativeBorelLocalForcing p + complexSegmentIntegral
        (fun s => (deriv slitBorelH (p - s) - 1) * nativeBorelPrimitiveQ s) (1 / 2) p := by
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
  obtain ⟨V, _, hcv, haV, hpV, hsub⟩ :=
    exists_convex_path_patch (borelSlit_open.inter isOpen_ball) (hstar.segment_subset hpU)
  have hS : V ⊆ borelSlit := hsub.trans inter_subset_left
  have hH := slitBorelH_analytic.mono hS
  have hQ := nativeBorelPrimitiveQ_analytic.mono hS
  have hmem (s : ℂ) (hs : s ∈ V) : p - s ∈ borelSlit := by
    apply unit_ball_subset_borelSlit
    simpa only [mem_ball, dist_zero_right, dist_eq_norm, norm_sub_rev, sub_zero] using (hsub hs).2
  have href : AnalyticOnNhd ℂ (fun s => slitBorelH (p - s)) V :=
    fun s hs => (slitBorelH_analytic _ (hmem s hs)).comp (analyticAt_const.sub analyticAt_id)
  have href' : AnalyticOnNhd ℂ (fun s => deriv slitBorelH (p - s)) V :=
    fun s hs => (slitBorelH_analytic.deriv _ (hmem s hs)).comp (analyticAt_const.sub analyticAt_id)
  have hprod1 := complexSegmentIntegral_product_rule hcv
    (continuous_id.continuousOn : ContinuousOn (fun s : ℂ => s) V)
    (continuous_const.continuousOn : ContinuousOn (fun _ : ℂ => (1 : ℂ)) V)
    hQ.continuousOn hH.continuousOn (fun s _ => hasDerivAt_id s)
    (fun s hs => nativeBorelPrimitiveQ_hasDerivAt (hS hs)) haV hpV
  simp only [one_mul, nativeBorelPrimitiveQ_anchor, mul_zero, sub_zero, id_eq] at hprod1
  have hprod2 := complexSegmentIntegral_product_rule hcv href.continuousOn href'.neg.continuousOn
    hQ.continuousOn hH.continuousOn
    (fun s hs => by
      simpa only [Function.comp_def, Pi.neg_apply, mul_neg, mul_one] using
        ((slitBorelH_analytic _ (hmem s hs)).differentiableAt.hasDerivAt).comp s
          ((hasDerivAt_id s).const_sub p))
    (fun s hs => nativeBorelPrimitiveQ_hasDerivAt (hS hs)) haV hpV
  simp only [sub_self, slitBorelH_zero, nativeBorelPrimitiveQ_anchor, mul_zero, zero_mul,
    Pi.neg_apply, neg_mul, complexSegmentIntegral_neg] at hprod2
  have hadd := complexSegmentIntegral_add hcv (analyticOnNhd_id.mul hH).continuousOn
    (href.mul hH).continuousOn haV hpV
  have he : (fun s : ℂ => s * slitBorelH s + slitBorelH (p - s) * slitBorelH s) =
      (fun s => (s + slitBorelH (p - s)) * slitBorelH s) := by funext s; ring
  rw [he] at hadd
  have hmemory := complexSegmentIntegral_add hcv (href'.mul hQ).continuousOn
    hQ.neg.continuousOn haV hpV
  have he' : (fun s : ℂ => deriv slitBorelH (p - s) * nativeBorelPrimitiveQ s +
      -nativeBorelPrimitiveQ s) =
      (fun s => (deriv slitBorelH (p - s) - 1) * nativeBorelPrimitiveQ s) := by funext s; ring
  change complexSegmentIntegral (fun s => deriv slitBorelH (p - s) * nativeBorelPrimitiveQ s +
    -nativeBorelPrimitiveQ s) (1 / 2) p =
    complexSegmentIntegral (fun s => deriv slitBorelH (p - s) * nativeBorelPrimitiveQ s) (1 / 2) p +
    complexSegmentIntegral (fun s => -nativeBorelPrimitiveQ s) (1 / 2) p at hmemory
  rw [he', complexSegmentIntegral_neg] at hmemory
  have hmain := slitBorelH_localVolterra_on_slit hp hne
  rw [nativeBorelPrimitiveQ_deriv hp]
  linear_combination hmain + hadd + hprod1 + hprod2 - hmemory

/-- The same primitive in the local coordinate z=1-p. -/
def nativeBorelLocalQ (z : ℂ) : ℂ := nativeBorelPrimitiveQ (1 - z)

lemma nativeBorelLocalQ_hasDerivAt {z : ℂ} (hz : 1 - z ∈ borelSlit) :
    HasDerivAt nativeBorelLocalQ (-slitBorelH (1 - z)) z := by
  change HasDerivAt (fun w : ℂ => nativeBorelPrimitiveQ (1 - w)) _ z
  simpa only [Function.comp_def, mul_neg, mul_one] using
    (nativeBorelPrimitiveQ_hasDerivAt hz).comp z ((hasDerivAt_id z).const_sub 1)

/-- The leading coefficients are exactly z(2-z) and -(1-z), hence indicial
exponent 1/2. The integral still contains only previously constructed objects. -/
theorem nativeBorelLocalQ_indicial_equation {z : ℂ}
    (hz : 1 - z ∈ borelSlit) (hne : ‖z‖ < (1 / 4 : ℝ)) :
    z * (2 - z) * deriv nativeBorelLocalQ z - (1 - z) * nativeBorelLocalQ z =
      nativeBorelLocalForcing (1 - z) + complexSegmentIntegral
        (fun s => (deriv slitBorelH (1 - z - s) - 1) * nativeBorelPrimitiveQ s)
        (1 / 2) (1 - z) := by
  have hn : ‖(1 - z) - 1‖ < (1 / 4 : ℝ) := by simpa only [sub_sub_cancel_left, norm_neg] using hne
  have he := nativeBorelPrimitiveQ_equation hz hn
  rw [nativeBorelPrimitiveQ_deriv hz] at he
  rw [(nativeBorelLocalQ_hasDerivAt hz).deriv]
  unfold nativeBorelLocalQ
  linear_combination he

/-- The exact Euler operator `z d/dz - 1/2`, multiplied by the analytic unit
`2-z`; all remaining terms are actual, explicitly defined integrals. -/
theorem nativeBorelLocalQ_euler_equation {z : ℂ}
    (hz : 1 - z ∈ borelSlit) (hne : ‖z‖ < (1 / 4 : ℝ)) :
    (2 - z) * (z * deriv nativeBorelLocalQ z - (1 / 2 : ℂ) * nativeBorelLocalQ z) =
      nativeBorelLocalForcing (1 - z) + complexSegmentIntegral
        (fun s => (deriv slitBorelH (1 - z - s) - 1) * nativeBorelPrimitiveQ s)
        (1 / 2) (1 - z) - (z / 2) * nativeBorelLocalQ z := by
  linear_combination nativeBorelLocalQ_indicial_equation hz hne

end WP.Analysis.PainleveBorel
