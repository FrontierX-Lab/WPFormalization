import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceForcing
import Papers.WP.Proof.Analysis.Painleve.Borel.LaplaceForwardConvolution
import Papers.WP.Proof.Analysis.Painleve.Borel.RayVolterraScaling

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

lemma nativeLaplaceIntegrand_zero_rewrite (u x : ℂ) (t : ℝ) :
    nativeLaplaceIntegrand 0 u x t=
      Complex.exp (-(x*u)*(t:ℂ))*(slitBorelH ((t:ℂ)*u)*u) := by
  simp only [nativeLaplaceIntegrand, pow_zero, one_mul]
  rw [show -x*((t:ℂ)*u)=-(x*u)*(t:ℂ) by ring]
  ring

lemma nativeLaplaceIntegrand_one_rewrite (u x : ℂ) (t : ℝ) :
    -nativeLaplaceIntegrand 1 u x t=
      Complex.exp (-(x*u)*(t:ℂ))*(((t:ℂ)*u)*slitBorelH ((t:ℂ)*u)*u) := by
  simp only [nativeLaplaceIntegrand, pow_one]
  rw [show -x*((t:ℂ)*u)=-(x*u)*(t:ℂ) by ring]
  ring

lemma rayBorel_exp_integrable {u x : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(x*u)*(t:ℂ))*
      (slitBorelH ((t:ℂ)*u)*u)) (Ioi 0) := by
  apply (nativeLaplaceMoment_integrable 0 hunit him hx).congr
  exact ae_of_all _ (nativeLaplaceIntegrand_zero_rewrite u x)

lemma rayBorel_first_exp_integrable {u x : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(x*u)*(t:ℂ))*
      (((t:ℂ)*u)*slitBorelH ((t:ℂ)*u)*u)) (Ioi 0) := by
  apply ((nativeLaplaceMoment_integrable 1 hunit him hx).neg).congr
  exact ae_of_all _ (nativeLaplaceIntegrand_one_rewrite u x)

lemma rayBorel_exp_integral (u x : ℂ) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-(x*u)*(t:ℂ))*
      (slitBorelH ((t:ℂ)*u)*u))=nativeLaplace u x := by
  simp only [nativeLaplace, nativeLaplaceMoment, nativeLaplaceIntegrand_zero_rewrite]

lemma rayBorel_first_exp_integral (u x : ℂ) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-(x*u)*(t:ℂ))*
      (((t:ℂ)*u)*slitBorelH ((t:ℂ)*u)*u))= -nativeLaplaceMoment 1 u x := by
  simp_rw [← nativeLaplaceIntegrand_one_rewrite]
  exact integral_neg _

lemma rayConvolution_exp_rewrite (u x : ℂ) (t : ℝ) :
    Complex.exp (-x*((t:ℂ)*u))*segmentConvolution slitBorelH slitBorelH ((t:ℂ)*u)*u=
      Complex.exp (-(x*u)*(t:ℂ))*(∫ s : ℝ in 0..t,
        (slitBorelH ((s:ℂ)*u)*u)*(slitBorelH (((t-s:ℝ):ℂ)*u)*u)) := by
  rw [mul_assoc, ray_segmentConvolution]
  congr 2
  ring

lemma nativeLaplace_convolution_integrable {u x : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    IntegrableOn (fun t : ℝ => Complex.exp (-x*((t:ℂ)*u))*
      segmentConvolution slitBorelH slitBorelH ((t:ℂ)*u)*u) (Ioi 0) := by
  simp_rw [rayConvolution_exp_rewrite]
  exact expWeighted_forwardConvolution_integrable (a := x*u)
    (f := fun t : ℝ => slitBorelH ((t:ℂ)*u)*u)
    (g := fun t : ℝ => slitBorelH ((t:ℂ)*u)*u) (rayBorel_exp_integrable hunit him hx)
    (rayBorel_exp_integrable hunit him hx)

lemma nativeLaplace_convolution {u x : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-x*((t:ℂ)*u))*
      segmentConvolution slitBorelH slitBorelH ((t:ℂ)*u)*u)=(nativeLaplace u x)^2 := by
  simp_rw [rayConvolution_exp_rewrite]
  rw [expWeighted_forwardConvolution_integral (a := x*u)
    (f := fun t : ℝ => slitBorelH ((t:ℂ)*u)*u)
    (g := fun t : ℝ => slitBorelH ((t:ℂ)*u)*u) (rayBorel_exp_integrable hunit him hx)
    (rayBorel_exp_integrable hunit him hx), rayBorel_exp_integral, pow_two]

end WP.Analysis.PainleveBorel
