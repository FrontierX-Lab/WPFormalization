import Papers.WP.Proof.Analysis.Painleve.CCH.ActualGlobalRootCycles

/-! The actual global root-period kernels and their parameter derivatives.
The real endpoint weight is independent of the parameter. -/
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
namespace WP.Analysis.PainleveGlobalPeriods
open Complex Set Filter Metric MeasureTheory
open PainleveNativeElliptic PainleveCardano PainleveNote9FullDomain PainleveActualHat
open PainleveNativeLowerContour PainleveNativeContourVariation PainleveOriginalContour
open PainleveNativeExpandedLower PainleveNativeNote9Graph PainleveOriginalSchwarz
open PainleveSchwarzMiddle PainleveBorel
open scoped Topology

lemma globalH_open : IsOpen upperParameterDomain := isOpen_lt continuous_const Complex.continuous_im
lemma globalH_convex : Convex ℝ upperParameterDomain :=
  (convex_Ioi (0 : ℝ)).linear_preimage Complex.imLm
lemma globalScale31_analytic : AnalyticOnNhd ℂ segmentScale upperParameterDomain :=
  nativeRoot3_analytic.sub nativeRoot1_analytic
lemma globalScale23_analytic : AnalyticOnNhd ℂ hatSegmentScale upperParameterDomain :=
  nativeRoot3_analytic.sub nativeRoot2_analytic
lemma globalZeta_analytic : AnalyticOnNhd ℂ segmentZeta upperParameterDomain := by
  intro s hs
  exact (((nativeRoot1_analytic s hs).sub (nativeRoot3_analytic s hs)).div
    ((nativeRoot2_analytic s hs).sub (nativeRoot3_analytic s hs))
      (upper_lower_roots_ne hs)).inv (segmentModulus_ne_zero hs)

def globalRadicand (hat : Bool) (s : ℂ) (t : ℝ) : ℂ :=
  if hat then hatSegmentPoint s t - nativeRoot1 s else segmentZeta s - (t : ℂ)
def globalRadicandD (hat : Bool) (s : ℂ) (t : ℝ) : ℂ :=
  if hat then deriv nativeRoot2 s + deriv hatSegmentScale s * (t : ℂ) - deriv nativeRoot1 s
  else deriv segmentZeta s
def globalNormalizedKernel (hat : Bool) (s : ℂ) (t : ℝ) : ℂ :=
  (segmentWeight t : ℂ) * sqrt (globalRadicand hat s t)
def globalNormalizedKernelD (hat : Bool) (s : ℂ) (t : ℝ) : ℂ :=
  (segmentWeight t : ℂ) * (globalRadicandD hat s t / (2 * sqrt (globalRadicand hat s t)))
def globalNormalizedIntegral (hat : Bool) (s : ℂ) : ℂ :=
  ∫ t : ℝ in (0 : ℝ)..1, globalNormalizedKernel hat s t

lemma globalRadicand_analytic (hat : Bool) (t : ℝ) :
    AnalyticOnNhd ℂ (fun s => globalRadicand hat s t) upperParameterDomain := by
  cases hat
  · exact globalZeta_analytic.sub analyticOnNhd_const
  · exact (nativeRoot2_analytic.add (globalScale23_analytic.mul analyticOnNhd_const)).sub
      nativeRoot1_analytic

lemma globalRadicand_slit (hat : Bool) {s : ℂ} (hs : s ∈ upperParameterDomain) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) : globalRadicand hat s t ∈ slitPlane := by
  cases hat
  · exact segmentRadicand_slit hs t
  · left
    exact sub_pos.mpr (hatSegmentPoint_right_of_r1 hs ht)

lemma globalRadicand_hasDerivAt (hat : Bool) {s : ℂ} (hs : s ∈ upperParameterDomain) (t : ℝ) :
    HasDerivAt (fun q => globalRadicand hat q t) (globalRadicandD hat s t) s := by
  cases hat
  · exact ((globalZeta_analytic s hs).differentiableAt.hasDerivAt).sub_const (t : ℂ)
  · exact (((nativeRoot2_analytic s hs).differentiableAt.hasDerivAt).add
      (((globalScale23_analytic s hs).differentiableAt.hasDerivAt).mul_const (t : ℂ))).sub
        (nativeRoot1_analytic s hs).differentiableAt.hasDerivAt

lemma globalRadicand_joint (hat : Bool) :
    ContinuousOn (fun v : ℂ × ℝ => globalRadicand hat v.1 v.2)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun v : ℂ × ℝ => nativeRoot1 v.1)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    nativeRoot1_analytic.continuousOn.comp continuous_fst.continuousOn
      (fun _ hv => hv.1)
  have h2 : ContinuousOn (fun v : ℂ × ℝ => nativeRoot2 v.1)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    nativeRoot2_analytic.continuousOn.comp continuous_fst.continuousOn
      (fun _ hv => hv.1)
  have hA : ContinuousOn (fun v : ℂ × ℝ => hatSegmentScale v.1)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    globalScale23_analytic.continuousOn.comp continuous_fst.continuousOn
      (fun _ hv => hv.1)
  have hZ : ContinuousOn (fun v : ℂ × ℝ => segmentZeta v.1)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    globalZeta_analytic.continuousOn.comp continuous_fst.continuousOn
      (fun _ hv => hv.1)
  have ht : ContinuousOn (fun v : ℂ × ℝ => (v.2 : ℂ))
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn
  cases hat
  · exact hZ.sub ht
  · exact (h2.add (hA.mul ht)).sub h1

lemma globalRadicandD_joint (hat : Bool) :
    ContinuousOn (fun v : ℂ × ℝ => globalRadicandD hat v.1 v.2)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) := by
  have h1 : ContinuousOn (fun v : ℂ × ℝ => deriv nativeRoot1 v.1)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    nativeRoot1_analytic.deriv.continuousOn.comp continuous_fst.continuousOn
      (fun _ hv => hv.1)
  have h2 : ContinuousOn (fun v : ℂ × ℝ => deriv nativeRoot2 v.1)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    nativeRoot2_analytic.deriv.continuousOn.comp continuous_fst.continuousOn
      (fun _ hv => hv.1)
  have hA : ContinuousOn (fun v : ℂ × ℝ => deriv hatSegmentScale v.1)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    globalScale23_analytic.deriv.continuousOn.comp continuous_fst.continuousOn
      (fun _ hv => hv.1)
  have hZ : ContinuousOn (fun v : ℂ × ℝ => deriv segmentZeta v.1)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    globalZeta_analytic.deriv.continuousOn.comp continuous_fst.continuousOn
      (fun _ hv => hv.1)
  have ht : ContinuousOn (fun v : ℂ × ℝ => (v.2 : ℂ))
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp continuous_snd).continuousOn
  cases hat
  · exact hZ
  · exact (h2.add (hA.mul ht)).sub h1

lemma globalNormalizedKernel_joint (hat : Bool) :
    ContinuousOn (fun v : ℂ × ℝ => globalNormalizedKernel hat v.1 v.2)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hq : ContinuousOn (fun v : ℂ × ℝ => (segmentWeight v.2 : ℂ))
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (segmentWeight_continuous.comp continuous_snd)).continuousOn
  exact hq.mul (Complex.continuousOn_sqrt.comp (globalRadicand_joint hat)
    (fun v hv => globalRadicand_slit hat hv.1 hv.2))

lemma globalNormalizedKernelD_joint (hat : Bool) :
    ContinuousOn (fun v : ℂ × ℝ => globalNormalizedKernelD hat v.1 v.2)
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) := by
  have hq : ContinuousOn (fun v : ℂ × ℝ => (segmentWeight v.2 : ℂ))
      (upperParameterDomain ×ˢ Icc (0 : ℝ) 1) :=
    (Complex.continuous_ofReal.comp (segmentWeight_continuous.comp continuous_snd)).continuousOn
  have hR := Complex.continuousOn_sqrt.comp (globalRadicand_joint hat)
    (fun v hv => globalRadicand_slit hat hv.1 hv.2)
  exact hq.mul ((globalRadicandD_joint hat).div (continuousOn_const.mul hR)
    (fun v hv => mul_ne_zero (by norm_num) (complex_sqrt_ne_zero
      (Complex.slitPlane_ne_zero (globalRadicand_slit hat hv.1 hv.2)))))

lemma globalNormalizedKernel_hasDerivAt (hat : Bool) {s : ℂ} (hs : s ∈ upperParameterDomain)
    {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    HasDerivAt (fun q => globalNormalizedKernel hat q t) (globalNormalizedKernelD hat s t) s := by
  have hsl := globalRadicand_slit hat hs ht
  have hA : AnalyticAt ℂ (fun q => sqrt (globalRadicand hat q t)) s :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ hsl).comp
      (f := fun q : ℂ => globalRadicand hat q t) (globalRadicand_analytic hat t s hs)
  have hR := hA.differentiableAt.hasDerivAt
  have hF := globalRadicand_hasDerivAt hat hs t
  have he : 2 * sqrt (globalRadicand hat s t) *
      deriv (fun q => sqrt (globalRadicand hat q t)) s = globalRadicandD hat s t := by
    simpa only [Nat.cast_ofNat, Nat.reduceSub, pow_one] using
      (hR.pow 2).unique (hF.congr_of_eventuallyEq
        (Eventually.of_forall (fun q => lowerSqrt_square (globalRadicand hat q t))))
  have hd : deriv (fun q => sqrt (globalRadicand hat q t)) s =
      globalRadicandD hat s t / (2 * sqrt (globalRadicand hat s t)) := by
    apply (eq_div_iff (mul_ne_zero (by norm_num)
      (complex_sqrt_ne_zero (Complex.slitPlane_ne_zero hsl)))).mpr
    linear_combination he
  rw [hd] at hR
  exact hR.const_mul (segmentWeight t : ℂ)

/-- The compact bound is produced by the actual continuous derivative kernel,
not postulated as a differentiability premise. -/
theorem globalKernel_local_compact_bound (hat : Bool) {s : ℂ} (hs : s ∈ upperParameterDomain) :
    ∃ e : ℝ, 0 < e ∧ closedBall s e ⊆ upperParameterDomain ∧
      ∃ C : ℝ, ∀ q ∈ closedBall s e, ∀ t ∈ Icc (0 : ℝ) 1,
        ‖globalNormalizedKernelD hat q t‖ ≤ C := by
  obtain ⟨e, he, hb⟩ := Metric.mem_nhds_iff.mp (globalH_open.mem_nhds hs)
  have hsub : closedBall s (e / 2) ⊆ upperParameterDomain := by
    intro q hq
    exact hb (mem_ball.mpr ((mem_closedBall.mp hq).trans_lt (by linarith)))
  obtain ⟨C, hC⟩ := ((isCompact_closedBall s (e / 2)).prod
    (isCompact_Icc : IsCompact (Icc (0 : ℝ) 1))).exists_bound_of_continuousOn
      ((globalNormalizedKernelD_joint hat).mono (Set.prod_mono hsub Subset.rfl))
  exact ⟨e / 2, half_pos he, hsub, C, fun q hq t ht => hC (q, t) ⟨hq, ht⟩⟩

theorem globalNormalizedIntegral_hasDerivAt (hat : Bool) {s : ℂ}
    (hs : s ∈ upperParameterDomain) :
    HasDerivAt (globalNormalizedIntegral hat)
      (∫ t : ℝ in (0 : ℝ)..1, globalNormalizedKernelD hat s t) s :=
  hasDerivAt_unitInterval_integral_of_continuousOn globalH_open
    (globalNormalizedKernel_joint hat) (globalNormalizedKernelD_joint hat)
      (fun _ hs _ ht => globalNormalizedKernel_hasDerivAt hat hs ht) hs

theorem globalNormalizedIntegral_analytic (hat : Bool) :
    AnalyticOnNhd ℂ (globalNormalizedIntegral hat) upperParameterDomain :=
  DifferentiableOn.analyticOnNhd (fun _ hs =>
    (globalNormalizedIntegral_hasDerivAt hat hs).differentiableAt.differentiableWithinAt)
      globalH_open

lemma globalOriginalJ_normalized (s : ℂ) :
    globalOriginalJ s = (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
      segmentScale s ^ 2 * sqrt (segmentScale s) * globalNormalizedIntegral false s := rfl

lemma globalOriginalHat_normalized (s : ℂ) :
    globalOriginalHat s = (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
      hatSegmentScale s ^ 2 * globalNormalizedIntegral true s := by
  have he : hatSegmentRoot s = fun t => (I / ((Real.sqrt 3 : ℝ) : ℂ) * hatSegmentScale s) *
      globalNormalizedKernel true s t := by
    funext t
    simp only [hatSegmentRoot, globalNormalizedKernel, globalRadicand, ↓reduceIte]
    ring
  rw [globalOriginalHat, hatSegmentPeriod, he, intervalIntegral.integral_const_mul]
  unfold globalNormalizedIntegral
  ring

theorem globalOriginalJ_analytic : AnalyticOnNhd ℂ globalOriginalJ upperParameterDomain := by
  intro s hs
  have hS : AnalyticAt ℂ (fun q => sqrt (segmentScale q)) s :=
    (differentiableOn_sqrt.analyticOnNhd isOpen_slitPlane _ (segmentScale_slit hs)).comp
      (globalScale31_analytic s hs)
  have he : globalOriginalJ = fun q => (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
      segmentScale q ^ 2 * sqrt (segmentScale q) * globalNormalizedIntegral false q :=
    funext globalOriginalJ_normalized
  rw [he]
  exact (((analyticAt_const.mul ((globalScale31_analytic s hs).pow 2)).mul hS).mul
    (globalNormalizedIntegral_analytic false s hs))

theorem globalOriginalHat_analytic : AnalyticOnNhd ℂ globalOriginalHat upperParameterDomain := by
  have he : globalOriginalHat = fun q => (-2 * I / ((Real.sqrt 3 : ℝ) : ℂ)) *
      hatSegmentScale q ^ 2 * globalNormalizedIntegral true q := funext globalOriginalHat_normalized
  rw [he]
  exact (analyticOnNhd_const.mul (globalScale23_analytic.pow 2)).mul
    (globalNormalizedIntegral_analytic true)

end WP.Analysis.PainleveGlobalPeriods
