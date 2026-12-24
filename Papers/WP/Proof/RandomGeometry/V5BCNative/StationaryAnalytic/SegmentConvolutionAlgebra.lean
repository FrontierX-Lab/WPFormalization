import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionDerivative

/-! Generic algebra for the already defined literal straight-segment integral. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP.Analysis.PainleveBorel Set MeasureTheory

lemma segment_convolution_comm (f g:ℂ→ℂ) (z:ℂ) :
    segmentConvolution f g z=segmentConvolution g f z := by
  unfold segmentConvolution
  congr 1
  have he:=intervalIntegral.integral_comp_sub_left
    (fun t:ℝ=>g ((t:ℂ)*z)*f ((1-(t:ℂ))*z)) 1 (a:=0) (b:=1)
  norm_num only [sub_self,sub_zero] at he
  rw [←he]
  apply intervalIntegral.integral_congr
  intro t _
  dsimp only
  push_cast
  rw [show 1-(1-(t:ℂ))=(t:ℂ) by ring]
  exact mul_comm _ _

lemma segment_convolution_const_mul (f g:ℂ→ℂ) (c z:ℂ) :
    segmentConvolution (fun w=>c*f w) g z=c*segmentConvolution f g z := by
  unfold segmentConvolution
  simp_rw [mul_assoc]
  rw [intervalIntegral.integral_const_mul]
  ring

lemma segment_convolution_weight_self (f:ℂ→ℂ) (hf:Continuous f) (z:ℂ) :
    segmentConvolution (fun w=>w*f w) f z=(z/2)*segmentConvolution f f z := by
  have hi1:IntervalIntegrable (fun t:ℝ=>((t:ℂ)*z*f ((t:ℂ)*z))*f ((1-(t:ℂ))*z)) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hi2:IntervalIntegrable (fun t:ℝ=>f ((t:ℂ)*z)*((1-(t:ℂ))*z*f ((1-(t:ℂ))*z))) volume 0 1 := by
    apply Continuous.intervalIntegrable
    fun_prop
  have hs:=segment_convolution_comm (fun w=>w*f w) f z
  have he:segmentConvolution (fun w=>w*f w) f z+
      segmentConvolution f (fun w=>w*f w) z=z*segmentConvolution f f z := by
    unfold segmentConvolution
    rw [←mul_add,←intervalIntegral.integral_add hi1 hi2]
    have hint:(fun t:ℝ=>((t:ℂ)*z*f ((t:ℂ)*z))*f ((1-(t:ℂ))*z)+
        f ((t:ℂ)*z)*((1-(t:ℂ))*z*f ((1-(t:ℂ))*z)))=
        (fun t:ℝ=>z*(f ((t:ℂ)*z)*f ((1-(t:ℂ))*z))) := by
      funext t
      ring
    rw [hint,intervalIntegral.integral_const_mul]
  rw [←hs] at he
  linear_combination (1/2:ℂ)*he

lemma entire_segment_convolution_hasDerivAt (f g:ℂ→ℂ)
    (hf:Differentiable ℂ f) (hg:Differentiable ℂ g) (z:ℂ) :
    HasDerivAt (segmentConvolution f g)
      (f z*g 0+segmentConvolution f (deriv g) z) z := by
  exact segmentConvolution_hasDerivAt isOpen_univ convex_univ (mem_univ 0)
    (fun w _=>hf.analyticAt w) (fun w _=>hg.analyticAt w) (mem_univ z)

lemma entire_segment_convolution_hasDerivAt_left (f g:ℂ→ℂ)
    (hf:Differentiable ℂ f) (hg:Differentiable ℂ g) (z:ℂ) :
    HasDerivAt (segmentConvolution f g)
      (f 0*g z+segmentConvolution (deriv f) g z) z := by
  have hd:=entire_segment_convolution_hasDerivAt g f hg hf z
  have he:segmentConvolution g f=segmentConvolution f g:=
    funext (segment_convolution_comm g f)
  rw [he,segment_convolution_comm g (deriv f),mul_comm (g z)] at hd
  exact hd

end WP.V5.Brownian.StationaryAnalytic
