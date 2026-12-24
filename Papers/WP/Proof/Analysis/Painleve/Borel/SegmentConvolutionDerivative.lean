import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionAnalytic

/-! Derivatives of the actual straight-line Borel convolution. The endpoint
term is retained; no derivative of a formal convolution is substituted. -/
set_option maxHeartbeats 400000
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory Filter
open scoped Topology

lemma segmentConvolution_hasDerivAt {U : Set ℂ}
    (hU : IsOpen U) (hcv : Convex ℝ U) (h0 : 0 ∈ U)
    {f g : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) (hg : AnalyticOnNhd ℂ g U)
    {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (segmentConvolution f g)
      (f z * g 0 + segmentConvolution f (deriv g) z) z := by
  let A : ℂ × ℝ → ℂ := fun p => (p.2 : ℂ) * p.1
  let B : ℂ × ℝ → ℂ := fun p => (1 - (p.2 : ℂ)) * p.1
  have hA : Continuous A := by dsimp [A]; fun_prop
  have hB : Continuous B := by dsimp [B]; fun_prop
  have hAmem : MapsTo A (U ×ˢ Icc (0 : ℝ) 1) U := by
    intro p hp
    exact complex_real_fraction_mem hcv h0 hp.1 hp.2
  have hBmem : MapsTo B (U ×ˢ Icc (0 : ℝ) 1) U := by
    intro p hp
    have ht : 1 - p.2 ∈ Icc (0 : ℝ) 1 :=
      ⟨sub_nonneg.mpr hp.2.2, by linarith [hp.2.1]⟩
    simpa only [B, Complex.ofReal_sub, Complex.ofReal_one] using
      complex_real_fraction_mem hcv h0 hp.1 ht
  let F : ℂ → ℝ → ℂ := fun z t => f ((t : ℂ) * z) * g ((1 - (t : ℂ)) * z)
  let F' : ℂ → ℝ → ℂ := fun z t =>
    (deriv f ((t : ℂ) * z) * (t : ℂ)) * g ((1 - (t : ℂ)) * z) +
      f ((t : ℂ) * z) * (deriv g ((1 - (t : ℂ)) * z) * (1 - (t : ℂ)))
  have hcF : ContinuousOn (fun p : ℂ × ℝ => F p.1 p.2) (U ×ˢ Icc 0 1) :=
    (hf.continuousOn.comp hA.continuousOn hAmem).mul
      (hg.continuousOn.comp hB.continuousOn hBmem)
  have hcF' : ContinuousOn (fun p : ℂ × ℝ => F' p.1 p.2) (U ×ˢ Icc 0 1) := by
    exact (((hf.deriv.continuousOn.comp hA.continuousOn hAmem).mul
      (by fun_prop)).mul (hg.continuousOn.comp hB.continuousOn hBmem)).add
        ((hf.continuousOn.comp hA.continuousOn hAmem).mul
          ((hg.deriv.continuousOn.comp hB.continuousOn hBmem).mul (by fun_prop)))
  have hd (z : ℂ) (hz : z ∈ U) (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
      HasDerivAt (fun w => F w t) (F' z t) z := by
    have htf : HasDerivAt (fun w => f ((t : ℂ) * w))
        (deriv f ((t : ℂ) * z) * (t : ℂ)) z := by
      simpa only [Function.comp_def, mul_one] using
        ((hf ((t : ℂ) * z) (hAmem (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).comp z
          ((hasDerivAt_id z).const_mul (t : ℂ))
    have htg : HasDerivAt (fun w => g ((1 - (t : ℂ)) * w))
        (deriv g ((1 - (t : ℂ)) * z) * (1 - (t : ℂ))) z := by
      simpa only [Function.comp_def, mul_one] using
        ((hg ((1 - (t : ℂ)) * z) (hBmem (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).comp z
          ((hasDerivAt_id z).const_mul (1 - (t : ℂ)))
    exact htf.mul htg
  have hi := hasDerivAt_unitInterval_integral_of_continuousOn hU hcF hcF' hd hz
  have hprod := (hasDerivAt_id z).mul hi
  have hgint : IntervalIntegrable
      (fun t : ℝ => f ((t : ℂ) * z) * deriv g ((1 - (t : ℂ)) * z)) volume 0 1 :=
    segmentConvolution_intervalIntegrable (f := f) (g := deriv g) (z := z)
      hcv h0 hf.continuousOn hg.deriv.continuousOn hz
  have hFint : IntervalIntegrable (F z) volume 0 1 :=
    segmentConvolution_intervalIntegrable (f := f) (g := g) (z := z)
      hcv h0 hf.continuousOn hg.continuousOn hz
  have hslice : ContinuousOn (F' z) (Icc (0 : ℝ) 1) := by
    change ContinuousOn ((fun p : ℂ × ℝ => F' p.1 p.2) ∘ (fun t : ℝ => (z, t))) _
    exact hcF'.comp ((continuous_const (y := z)).prodMk continuous_id).continuousOn
      (fun t ht => ⟨hz, ht⟩)
  have hF'int : IntervalIntegrable (F' z) volume 0 1 :=
    hslice.intervalIntegrable_of_Icc (by norm_num)
  let D : ℝ → ℂ := fun t => F z t + z * F' z t -
    z * (f ((t : ℂ) * z) * deriv g ((1 - (t : ℂ)) * z))
  have hDint : IntervalIntegrable D volume 0 1 :=
    (hFint.add (hF'int.const_mul z)).sub (hgint.const_mul z)
  have hFTC : ∫ t : ℝ in 0..1, D t = f z * g 0 := by
    have hreal (t : ℝ) (ht : t ∈ Icc (0 : ℝ) 1) :
        HasDerivAt (fun r : ℝ => (r : ℂ) * F z r) (D t) t := by
      have htf := ((hf _ (hAmem (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).scomp t
        (Complex.ofRealCLM.hasDerivAt.mul_const z)
      have htg := ((hg _ (hBmem (x := (z, t)) ⟨hz, ht⟩)).differentiableAt.hasDerivAt).scomp t
        ((Complex.ofRealCLM.hasDerivAt.const_sub (1 : ℂ)).mul_const z)
      convert Complex.ofRealCLM.hasDerivAt.mul (htf.mul htg) using 1
      · funext r
        simp only [F, Function.comp_def, Pi.mul_apply, Complex.ofRealCLM_apply]
      · simp only [D, F, F', A, B, Function.comp_def, Pi.mul_apply,
          Complex.ofRealCLM_apply, Complex.ofReal_one, smul_eq_mul, one_mul]
        ring
    have h := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := 1)
      (fun t ht => hreal t (by simpa only [uIcc_of_le zero_le_one] using ht)) hDint
    simpa only [F, Complex.ofReal_one, Complex.ofReal_zero, zero_mul, one_mul,
      sub_self, sub_zero, mul_zero] using h
  have hvalue : (∫ t : ℝ in 0..1, F z t) +
      z * (∫ t : ℝ in 0..1, F' z t) =
      f z * g 0 + segmentConvolution f (deriv g) z := by
    rw [show (∫ t : ℝ in 0..1, D t) =
      (∫ t : ℝ in 0..1, F z t) + z * (∫ t : ℝ in 0..1, F' z t) -
        segmentConvolution f (deriv g) z by
      dsimp only [D, segmentConvolution]
      rw [intervalIntegral.integral_sub (hFint.add (hF'int.const_mul z))
        (hgint.const_mul z), intervalIntegral.integral_add hFint (hF'int.const_mul z),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul]] at hFTC
    linear_combination hFTC
  exact hprod.congr_deriv (by simpa only [one_mul, id_eq] using hvalue)

lemma weightedSegmentPrimitive_hasDerivAt {U : Set ℂ}
    (hU : IsOpen U) (hcv : Convex ℝ U) (h0 : 0 ∈ U)
    {f : ℂ → ℂ} (hf : AnalyticOnNhd ℂ f U) {z : ℂ} (hz : z ∈ U) :
    HasDerivAt (fun p => p ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * f ((t : ℂ) * p)))
      (z * f z) z := by
  have he : (fun p => p ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * f ((t : ℂ) * p))) =
      segmentConvolution (fun w => w * f w) (fun _ => 1) :=
    funext (weightedSegmentPrimitive_eq_convolution f)
  rw [he]
  simpa only [segmentConvolution, deriv_const, mul_zero, intervalIntegral.integral_zero,
    mul_one, add_zero] using
      segmentConvolution_hasDerivAt hU hcv h0 (analyticOnNhd_id.mul hf)
        (analyticOnNhd_const (v := (1 : ℂ))) hz

end WP.Analysis.PainleveBorel
