import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplaceConvolution

noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory

def slitBorelPrimitive (p : ℂ) : ℂ :=
  p^2*(∫ r : ℝ in 0..1, (r:ℂ)*slitBorelH ((r:ℂ)*p))

lemma rayPrimitive_exp_rewrite (u x : ℂ) (t : ℝ) :
    Complex.exp (-x*((t:ℂ)*u))*slitBorelPrimitive ((t:ℂ)*u)*u=
      (Complex.exp (-(x*u)*(t:ℂ))*(∫ s : ℝ in 0..t,
        ((s:ℂ)*u)*slitBorelH ((s:ℂ)*u)*u))*u := by
  unfold slitBorelPrimitive
  rw [ray_weightedPrimitive]
  congr 3
  ring

lemma rayExp_integrable {u x : ℂ} (him : u.im≠0) (hx : x∈nativeLaplaceDomain u) :
    IntegrableOn (fun t : ℝ => Complex.exp (-(x*u)*(t:ℂ))) (Ioi 0) :=
  integrableOn_exp_mul_complex_Ioi (by simpa using nativeLaplaceDomain_mul_re_pos him hx) 0

lemma rayExp_integral {u x : ℂ} (him : u.im≠0) (hx : x∈nativeLaplaceDomain u) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-(x*u)*(t:ℂ)))=1/(x*u) := by
  simpa using integral_exp_mul_complex_Ioi
    (a := -(x*u)) (by simpa using nativeLaplaceDomain_mul_re_pos him hx) 0

lemma nativeLaplace_primitive_integrable {u x : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    IntegrableOn (fun t : ℝ => Complex.exp (-x*((t:ℂ)*u))*
      slitBorelPrimitive ((t:ℂ)*u)*u) (Ioi 0) := by
  simp_rw [rayPrimitive_exp_rewrite]
  have hg : IntegrableOn (fun t : ℝ => Complex.exp (-(x*u)*(t:ℂ))*(1:ℂ)) (Ioi 0) := by
    simpa using rayExp_integrable him hx
  have hi := expWeighted_forwardConvolution_integrable (a := x*u)
    (f := fun t : ℝ => ((t:ℂ)*u)*slitBorelH ((t:ℂ)*u)*u) (g := fun _ => 1)
    (rayBorel_first_exp_integrable hunit him hx) hg
  change Integrable _ (volume.restrict (Ioi (0:ℝ)))
  simpa only [mul_one] using hi.mul_const u

lemma nativeLaplace_primitive {u x : ℂ} (hunit : ‖u‖=1) (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    (∫ t : ℝ in Ioi 0, Complex.exp (-x*((t:ℂ)*u))*
      slitBorelPrimitive ((t:ℂ)*u)*u)= -nativeLaplaceMoment 1 u x/x := by
  have hu : u≠0 := by intro h; simp [h] at him
  have hx0 := nativeLaplaceDomain_ne_zero him hx
  simp_rw [rayPrimitive_exp_rewrite]
  rw [integral_mul_const]
  have hg : IntegrableOn (fun t : ℝ => Complex.exp (-(x*u)*(t:ℂ))*(1:ℂ)) (Ioi 0) := by
    simpa using rayExp_integrable him hx
  have he := expWeighted_forwardConvolution_integral (a := x*u)
    (f := fun t : ℝ => ((t:ℂ)*u)*slitBorelH ((t:ℂ)*u)*u) (g := fun _ => 1)
    (rayBorel_first_exp_integrable hunit him hx) hg
  simp only [mul_one] at he
  rw [he, rayBorel_first_exp_integral, rayExp_integral him hx]
  field_simp

end WP.Analysis.PainleveBorel
