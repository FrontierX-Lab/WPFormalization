import Papers.WP.Proof.Analysis.Painleve.CCH.NativeLowerContourPeriod
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Actual upper-domain boundary continuity and domination. Ordinary complex
sqrt continuity is not used at a negative-real boundary radicand. -/
noncomputable section
namespace WP.Analysis.PainleveNativeLowerContour
open Complex Set Filter MeasureTheory PainleveNativeElliptic
open scoped Topology

def lowerUpperSqrtFormula (z : ℂ) : ℂ :=
  ((Real.sqrt ((‖z‖ + z.re) / 2) : ℝ) : ℂ) +
    ((Real.sqrt ((‖z‖ - z.re) / 2) : ℝ) : ℂ) * I

lemma lowerUpperSqrtFormula_continuous : Continuous lowerUpperSqrtFormula := by
  unfold lowerUpperSqrtFormula
  fun_prop

lemma lowerSqrt_eq_upperFormula {z : ℂ} (hz : 0 ≤ z.im) :
    sqrt z = lowerUpperSqrtFormula z := by
  rw [Complex.sqrt_eq_real_add_ite]
  simp [lowerUpperSqrtFormula, hz]

lemma lowerSqrt_tendsto_of_upper {α : Type*} {l : Filter α} {f : α → ℂ} {z : ℂ}
    (hf : Tendsto f l (𝓝 z)) (hu : ∀ᶠ x in l, 0 ≤ (f x).im) (hz : 0 ≤ z.im) :
    Tendsto (fun x => sqrt (f x)) l (𝓝 (sqrt z)) := by
  have hh := lowerUpperSqrtFormula_continuous.continuousAt.tendsto.comp hf
  rw [← lowerSqrt_eq_upperFormula hz] at hh
  exact hh.congr' (hu.mono fun x hx => (lowerSqrt_eq_upperFormula hx).symm)

lemma lowerLineRoot_zero_tendsto (t : ℝ) :
    Tendsto (fun s => lowerLineRoot s (t : ℂ)) (𝓝[lowerContourDomain] (0 : ℂ))
      (𝓝 (lowerLineRoot 0 (t : ℂ))) := by
  have hF : ContinuousAt (fun s => nativeCubic (lowerLineCoordinate (t : ℂ)) s) 0 := by
    unfold nativeCubic
    fun_prop
  have hu : ∀ᶠ s in 𝓝[lowerContourDomain] (0 : ℂ),
      0 ≤ (nativeCubic (lowerLineCoordinate (t : ℂ)) s).im := by
    filter_upwards [self_mem_nhdsWithin] with s hs
    rw [lowerLine_cubic_im]
    exact hs.1.le
  have hz : 0 ≤ (nativeCubic (lowerLineCoordinate (t : ℂ)) 0).im := by
    rw [lowerLine_cubic_im]
    norm_num
  exact (lowerSqrt_tendsto_of_upper (hF.tendsto.mono_left nhdsWithin_le_nhds) hu hz).neg

lemma lowerLineRoot_zero_real_continuous :
    Continuous (fun t : ℝ => lowerLineRoot 0 (t : ℂ)) := by
  have hF : Continuous (fun t : ℝ => nativeCubic (lowerLineCoordinate (t : ℂ)) 0) := by
    unfold nativeCubic lowerLineCoordinate
    fun_prop
  have he : (fun t : ℝ => lowerLineRoot 0 (t : ℂ)) =
      fun t : ℝ => -lowerUpperSqrtFormula (nativeCubic (lowerLineCoordinate (t : ℂ)) 0) := by
    funext t
    rw [lowerLineRoot, lowerSqrt_eq_upperFormula (by rw [lowerLine_cubic_im]; norm_num)]
  rw [he]
  exact (lowerUpperSqrtFormula_continuous.comp hF).neg

lemma lowerArcRoot_zero_eq_reference (t : ℝ) :
    lowerArcRoot 0 (t : ℂ) = lowerArcReferenceRoot (t : ℂ) := by
  simp only [lowerArcRoot, lowerArcRatio, div_self (lowerArc_cubic_zero_ne_zero t),
    sqrt_one, mul_one]

lemma lowerArcRatio_zero_control (s : ℂ) (t : ℝ) :
    ‖lowerArcRatio s (t : ℂ) - 1‖ ≤ 3 * ‖s‖ := by
  rw [lowerArcRatio_eq, add_sub_cancel_left, norm_div]
  have hd := lowerArc_cubic_zero_norm_lower t
  apply (div_le_iff₀ (lt_of_lt_of_le (by norm_num) hd)).mpr
  nlinarith [mul_nonneg (norm_nonneg s)
    (sub_nonneg.mpr (lowerArc_cubic_zero_norm_lower t))]

lemma lowerArcRoot_zero_parameter_continuous (t : ℝ) :
    ContinuousAt (fun s => lowerArcRoot s (t : ℂ)) 0 := by
  have hq : ContinuousAt (fun s => lowerArcRatio s (t : ℂ)) 0 := by
    unfold lowerArcRatio nativeCubic
    fun_prop
  have hq0 : lowerArcRatio 0 (t : ℂ) = 1 := by
    simp only [lowerArcRatio, div_self (lowerArc_cubic_zero_ne_zero t)]
  have hs : ContinuousAt sqrt (lowerArcRatio 0 (t : ℂ)) := by
    rw [hq0]
    exact Complex.continuousAt_sqrt (Or.inl (by norm_num))
  exact continuousAt_const.mul (hs.comp (f := fun s => lowerArcRatio s (t : ℂ)) hq)

lemma lowerArcRoot_zero_real_continuous :
    Continuous (fun t : ℝ => lowerArcRoot 0 (t : ℂ)) := by
  have hw : Continuous (fun t : ℝ => lowerArcAuxRadicand (t : ℂ)) := by
    unfold lowerArcAuxRadicand
    fun_prop
  have hsq : Continuous (fun t : ℝ => sqrt (lowerArcAuxRadicand (t : ℂ))) :=
    continuous_iff_continuousAt.mpr fun t =>
      (Complex.continuousAt_sqrt (Or.inl (lowerArcAuxRadicand_real_pos t).le)).comp
        (f := fun t : ℝ => lowerArcAuxRadicand (t : ℂ)) hw.continuousAt
  have he : Continuous (fun t : ℝ => exp (-((Real.pi : ℂ) * I) * (t : ℂ) / 2)) := by
    fun_prop
  have hr : Continuous (fun t : ℝ => lowerArcReferenceRoot (t : ℂ)) :=
    (lowerArcCoordinate_real_continuous.neg.mul (he.mul hsq)).div_const _
  simpa only [lowerArcRoot_zero_eq_reference] using hr

lemma lowerCubicRoot_norm_bound {u s r : ℂ} (hu : ‖u‖ ≤ 4) (hs : ‖s‖ ≤ 1)
    (hr : r ^ 2 = nativeCubic u s) : ‖r‖ ≤ 7 := by
  have he := congrArg (fun z : ℂ => ‖z‖) hr
  rw [norm_pow] at he
  have hF : ‖nativeCubic u s‖ ≤ ‖u‖ ^ 3 / 3 + ‖u‖ ^ 2 + ‖s‖ := by
    unfold nativeCubic
    grw [norm_add_le, norm_add_le, norm_div, norm_pow, norm_pow]
    norm_num
  have h3 : ‖u‖ ^ 3 ≤ (4 : ℝ) ^ 3 := pow_le_pow_left₀ (norm_nonneg _) hu 3
  have h2 : ‖u‖ ^ 2 ≤ (4 : ℝ) ^ 2 := pow_le_pow_left₀ (norm_nonneg _) hu 2
  nlinarith [norm_nonneg r]

lemma lowerLineCoordinate_norm_upper {t : ℝ} (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖lowerLineCoordinate (t : ℂ)‖ ≤ 4 := by
  have he : lowerLineCoordinate (t : ℂ) = ((-4 + 5 * t : ℝ) : ℂ) := by
    push_cast
    rfl
  rw [he, Complex.norm_real, Real.norm_eq_abs]
  exact abs_le.mpr ⟨by linarith [ht.1], by linarith [ht.2]⟩

lemma lowerArcCoordinate_norm_upper (t : ℝ) : ‖lowerArcCoordinate (t : ℂ)‖ ≤ 4 := by
  calc
    ‖lowerArcCoordinate (t : ℂ)‖ ≤ ‖(-3 / 2 : ℂ)‖ +
        ‖(5 / 2 : ℂ) * lowerArcPhase (t : ℂ)‖ := norm_add_le _ _
    _ = 4 := by rw [norm_mul, lowerArcPhase_real_norm]; norm_num

lemma lowerBoundary_integrand_bound {s : ℂ} (hs : ‖s‖ ≤ 1) {t : ℝ}
    (ht : t ∈ Icc (0 : ℝ) 1) :
    ‖lowerLineRoot s (t : ℂ) * lowerLineVelocity (t : ℂ) +
      lowerArcRoot s (t : ℂ) * lowerArcVelocity (t : ℂ)‖ ≤ 70 * (1 + Real.pi) := by
  have hl := lowerCubicRoot_norm_bound (lowerLineCoordinate_norm_upper ht) hs
    (lowerLineRoot_square s t)
  have ha := lowerCubicRoot_norm_bound (lowerArcCoordinate_norm_upper t) hs
    (lowerArcRoot_square s t)
  have hv : ‖lowerArcVelocity (t : ℂ)‖ = (5 / 2 : ℝ) * Real.pi := by
    simp only [lowerArcVelocity, norm_mul, norm_neg, norm_I, Complex.norm_real,
      Real.norm_eq_abs, abs_of_pos Real.pi_pos, lowerArcPhase_real_norm]
    norm_num
  calc
    _ ≤ ‖lowerLineRoot s (t : ℂ)‖ * 5 +
        ‖lowerArcRoot s (t : ℂ)‖ * ((5 / 2 : ℝ) * Real.pi) := by
      simpa only [norm_mul, lowerLineVelocity, hv, Complex.norm_ofNat] using
        norm_add_le (lowerLineRoot s (t : ℂ) * lowerLineVelocity (t : ℂ))
          (lowerArcRoot s (t : ℂ) * lowerArcVelocity (t : ℂ))
    _ ≤ 70 * (1 + Real.pi) := by nlinarith [Real.pi_pos]

lemma nativeLowerContourPeriod_zero_integrable :
    IntervalIntegrable (fun t : ℝ => lowerLineRoot 0 (t : ℂ) * lowerLineVelocity (t : ℂ))
      volume 0 1 ∧
    IntervalIntegrable (fun t : ℝ => lowerArcRoot 0 (t : ℂ) * lowerArcVelocity (t : ℂ))
      volume 0 1 :=
  ⟨(lowerLineRoot_zero_real_continuous.mul continuous_const).intervalIntegrable 0 1,
    (lowerArcRoot_zero_real_continuous.mul lowerArcVelocity_real_continuous).intervalIntegrable 0 1⟩

/-- The actual old period tends to its actual total definition at zero. -/
theorem nativeLowerContourPeriod_zero_limit :
    Tendsto nativeLowerContourPeriod (𝓝[lowerContourDomain] (0 : ℂ))
      (𝓝 (nativeLowerContourPeriod 0)) := by
  let F : ℂ → ℝ → ℂ := fun s t => lowerLineRoot s (t : ℂ) * lowerLineVelocity (t : ℂ) +
    lowerArcRoot s (t : ℂ) * lowerArcVelocity (t : ℂ)
  have hh : Tendsto (fun s => ∫ t : ℝ in (0 : ℝ)..1, F s t)
      (𝓝[lowerContourDomain] (0 : ℂ)) (𝓝 (∫ t : ℝ in (0 : ℝ)..1, F 0 t)) := by
    apply intervalIntegral.tendsto_integral_filter_of_dominated_convergence
      (bound := fun _ => 70 * (1 + Real.pi))
    · filter_upwards [self_mem_nhdsWithin] with s hs
      have hi := (nativeLowerContourPeriod_integrable hs).1.add
        (nativeLowerContourPeriod_integrable hs).2
      simpa only [uIoc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using hi.1.aestronglyMeasurable
    · have hn : ∀ᶠ s in 𝓝[lowerContourDomain] (0 : ℂ), ‖s‖ < 1 :=
        (Metric.eventually_nhds_iff.mpr ⟨1, by norm_num, fun s hs => by
          simpa only [dist_zero_right] using hs⟩).filter_mono nhdsWithin_le_nhds
      filter_upwards [hn] with s hs
      exact Filter.Eventually.of_forall fun t ht => lowerBoundary_integrand_bound hs.le
        (by simpa only [uIcc_of_le (by norm_num : (0 : ℝ) ≤ 1)] using uIoc_subset_uIcc ht)
    · exact intervalIntegrable_const
    · exact Filter.Eventually.of_forall fun t _ =>
        ((lowerLineRoot_zero_tendsto t).mul_const (lowerLineVelocity (t : ℂ))).add
          (((lowerArcRoot_zero_parameter_continuous t).tendsto.mono_left
            nhdsWithin_le_nhds).mul_const (lowerArcVelocity (t : ℂ)))
  have h0 : (∫ t : ℝ in (0 : ℝ)..1, F 0 t) = nativeLowerContourPeriod 0 :=
    intervalIntegral.integral_add nativeLowerContourPeriod_zero_integrable.1
      nativeLowerContourPeriod_zero_integrable.2
  rw [h0] at hh
  apply hh.congr'
  filter_upwards [self_mem_nhdsWithin] with s hs
  exact (intervalIntegral.integral_add (nativeLowerContourPeriod_integrable hs).1
    (nativeLowerContourPeriod_integrable hs).2)

end WP.Analysis.PainleveNativeLowerContour
