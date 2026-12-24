import Papers.WP.Proof.Analysis.Painleve.Borel.ActualLaplacePrimitive

/-! The actual Laplace integral of the constructed Borel function solves the
original native PI equation, on its proved convergence half-plane. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set MeasureTheory
open WP.External.PainleveAnalytic

lemma slitBorelH_native_integral_equation {p : ℂ} (hp : p∈borelSlit) :
    (p^2-1)*slitBorelH p=(196/1875:ℂ)*p^3+slitBorelPrimitive p+
      (1/2:ℂ)*segmentConvolution slitBorelH slitBorelH p := by
  rw [slitBorelH_nativeVolterra_equation hp]
  unfold nativeVolterraRhs slitBorelPrimitive
  rw [← mul_assoc, mul_inv_cancel₀ (slit_denominator_ne_zero hp), one_mul]

lemma nativeLaplace_integrand_equation {u : ℂ} (him : u.im≠0) (x : ℂ) (t : ℝ) :
    nativeLaplaceIntegrand 2 u x t-nativeLaplaceIntegrand 0 u x t=
      Complex.exp (-x*((t:ℂ)*u))*slitBorelPrimitive ((t:ℂ)*u)*u+
      (1/2:ℂ)*(Complex.exp (-x*((t:ℂ)*u))*
        segmentConvolution slitBorelH slitBorelH ((t:ℂ)*u)*u)+
      Complex.exp (-x*((t:ℂ)*u))*((196/1875:ℂ)*((t:ℂ)*u)^3)*u := by
  have hp := borelRayStrip_subset_borelSlit him (borelRayStrip_ray_mem him t)
  have he := congrArg (fun z : ℂ => Complex.exp (-x*((t:ℂ)*u))*z*u)
    (slitBorelH_native_integral_equation hp)
  unfold nativeLaplaceIntegrand
  linear_combination he

lemma nativeLaplace_forcing_integrable {u x : ℂ} (him : u.im≠0)
    (hx : x∈nativeLaplaceDomain u) :
    IntegrableOn (fun t : ℝ => Complex.exp (-x*((t:ℂ)*u))*
      ((196/1875:ℂ)*((t:ℂ)*u)^3)*u) (Ioi 0) := by
  apply ((rayPolynomial_exp_integrable 3 (nativeLaplaceDomain_mul_re_pos him hx)).const_mul
    (196/1875:ℂ)).congr
  exact ae_of_all _ (fun t => by ring)

/-- A proved equation of the actual off-ray Laplace integral. This is not a
classification or uniqueness assertion about all `NativeSmall` functions. -/
theorem nativeLaplace_ode {u : ℂ} (hunit : ‖u‖=1) (him : u.im≠0) {x : ℂ}
    (hx : x∈nativeLaplaceDomain u) :
    deriv (deriv (nativeLaplace u)) x+deriv (nativeLaplace u) x/x-nativeLaplace u x-
      (nativeLaplace u x)^2/2-(392/625:ℂ)/x^4=0 := by
  have hP := nativeLaplace_primitive_integrable hunit him hx
  have hC := (nativeLaplace_convolution_integrable hunit him hx).const_mul (1/2:ℂ)
  have hF := nativeLaplace_forcing_integrable him hx
  have hi := integral_congr_ae (μ := volume.restrict (Ioi (0:ℝ)))
    (ae_of_all _ (nativeLaplace_integrand_equation him x))
  have hsum := integral_add (hP.add hC) hF
  have hsum' := integral_add hP hC
  simp only [Pi.add_apply] at hsum hsum'
  rw [integral_sub (nativeLaplaceMoment_integrable 2 hunit him hx)
      (nativeLaplaceMoment_integrable 0 hunit him hx), hsum, hsum', integral_const_mul,
    nativeLaplace_primitive hunit him hx, nativeLaplace_convolution hunit him hx,
    nativeLaplace_forcing him hx] at hi
  rw [nativeLaplace_second_deriv hunit him hx, nativeLaplace_deriv hunit him hx]
  change nativeLaplaceMoment 2 u x-nativeLaplace u x=
    -nativeLaplaceMoment 1 u x/x+(1/2:ℂ)*(nativeLaplace u x)^2+(392/625:ℂ)/x^4 at hi
  linear_combination hi

end WP.Analysis.PainleveBorel
