import Papers.WP.Proof.Analysis.Painleve.Borel.BorelConvolution

noncomputable section
namespace WP.Analysis.PainleveBorel
open MeasureTheory

lemma complex_intervalIntegral_scale (F : ℝ→ℂ) (t : ℝ) :
    (t:ℂ)*(∫ r : ℝ in 0..1, F (r*t))=∫ s : ℝ in 0..t, F s := by
  simpa only [zero_mul, one_mul, Complex.real_smul] using
    intervalIntegral.smul_integral_comp_mul_right F (a := 0) (b := 1) t

lemma ray_segmentConvolution (f g : ℂ→ℂ) (u : ℂ) (t : ℝ) :
    segmentConvolution f g ((t:ℂ)*u)*u=
      ∫ s : ℝ in 0..t, (f ((s:ℂ)*u)*u)*(g (((t-s:ℝ):ℂ)*u)*u) := by
  rw [← complex_intervalIntegral_scale
    (fun s : ℝ => (f ((s:ℂ)*u)*u)*(g (((t-s:ℝ):ℂ)*u)*u)) t]
  unfold segmentConvolution
  rw [mul_assoc, ← intervalIntegral.integral_mul_const,
    ← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  push_cast
  rw [show (1-(r:ℂ))*((t:ℂ)*u)=((t:ℂ)-(r:ℂ)*(t:ℂ))*u by ring]
  rw [show (r:ℂ)*((t:ℂ)*u)=((r:ℂ)*(t:ℂ))*u by ring]
  ring

lemma ray_weightedPrimitive (f : ℂ→ℂ) (u : ℂ) (t : ℝ) :
    ((t:ℂ)*u)^2*(∫ r : ℝ in 0..1, (r:ℂ)*f ((r:ℂ)*((t:ℂ)*u)))=
      ∫ s : ℝ in 0..t, ((s:ℂ)*u)*f ((s:ℂ)*u)*u := by
  rw [← complex_intervalIntegral_scale
    (fun s : ℝ => ((s:ℂ)*u)*f ((s:ℂ)*u)*u) t]
  rw [← intervalIntegral.integral_const_mul, ← intervalIntegral.integral_const_mul]
  apply intervalIntegral.integral_congr
  intro r _
  dsimp only
  push_cast
  rw [show (r:ℂ)*((t:ℂ)*u)=((r:ℂ)*(t:ℂ))*u by ring]
  ring

end WP.Analysis.PainleveBorel
