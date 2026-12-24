import Mathlib

noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MarkedQuotientTransport

/-- The spatial Hessian trace under complex multiplication. No symmetry of
the real bilinear Hessian is needed for cancellation of the mixed terms. -/
theorem real_bilinear_complex_trace (B : ℂ →L[ℝ] (ℂ →L[ℝ] ℂ)) (a : ℂ) :
    B a a + B (a*Complex.I) (a*Complex.I) =
      Complex.normSq a • (B 1 1 + B Complex.I Complex.I) := by
  have h (r t : ℝ) :
      B (r • (1:ℂ)+t • Complex.I) (r • (1:ℂ)+t • Complex.I) +
        B ((-t) • (1:ℂ)+r • Complex.I) ((-t) • (1:ℂ)+r • Complex.I) =
      (r^2+t^2) • (B 1 1+B Complex.I Complex.I) := by
    simp only [map_add,map_smul,_root_.add_apply,_root_.smul_apply,smul_add,smul_smul]
    module
  have ha : a=a.re • (1:ℂ)+a.im • Complex.I := by apply Complex.ext <;> simp
  have hI : a*Complex.I=(-a.im) • (1:ℂ)+a.re • Complex.I := by
    apply Complex.ext <;> simp
  calc
    B a a + B (a*Complex.I) (a*Complex.I) =
        B (a.re • (1:ℂ)+a.im • Complex.I) (a.re • (1:ℂ)+a.im • Complex.I) +
          B ((-a.im) • (1:ℂ)+a.re • Complex.I) ((-a.im) • (1:ℂ)+a.re • Complex.I) := by
      exact congrArg₂ (fun x y : ℂ => B x x+B y y) ha hI
    _ = (a.re^2+a.im^2) • (B 1 1+B Complex.I Complex.I) := h a.re a.im
    _ = _ := by simp only [Complex.normSq_apply,pow_two]

end WP.V5.Stage1.MarkedQuotientTransport


noncomputable section
set_option autoImplicit false
namespace WP.V5.Stage1.MarkedQuotientTransport
open Filter Set
open scoped Topology

/-- The actual second real derivative chain rule, retaining the map's second
term. This is proved from Mathlib derivatives rather than a new result field. -/
theorem second_fderiv_comp (F τ : ℂ → ℂ) (z v w : ℂ)
    (hF : ContDiffAt ℝ 2 F (τ z)) (hτ : ContDiffAt ℝ 2 τ z) :
    fderiv ℝ (fderiv ℝ (F ∘ τ)) z v w =
      fderiv ℝ F (τ z) (fderiv ℝ (fderiv ℝ τ) z v w) +
        fderiv ℝ (fderiv ℝ F) (τ z) (fderiv ℝ τ z v) (fderiv ℝ τ z w) := by
  have hFd := hF.differentiableAt (by norm_num)
  have hτd := hτ.differentiableAt (by norm_num)
  have hFD := (hF.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have hτD := (hτ.fderiv_right (m := 1) (by norm_num)).differentiableAt (by norm_num)
  have he : fderiv ℝ (F ∘ τ) =ᶠ[𝓝 z]
      (fun y => (fderiv ℝ F (τ y)).comp (fderiv ℝ τ y)) := by
    filter_upwards [hτ.eventually (by norm_num),
      hτd.continuousAt.eventually (hF.eventually (by norm_num))] with y hyτ hyF
    exact fderiv_comp y (hyF.differentiableAt (by norm_num))
      (hyτ.differentiableAt (by norm_num))
  have hc := (hFD.hasFDerivAt.comp z hτd.hasFDerivAt).clm_comp hτD.hasFDerivAt
  simp only [Function.comp_apply] at hc
  rw [he.fderiv_eq,hc.fderiv]
  simp

/-- A holomorphic change of coordinates transforms the genuine real Laplacian
by the squared complex derivative. Both the Hessian scaling and the harmonic
second-term cancellation are proved, with no PDE/spectral assumption. -/
theorem laplacian_comp_analytic (F τ : ℂ → ℂ) (z : ℂ)
    (hF : ContDiffAt ℝ 2 F (τ z)) (hτ : AnalyticAt ℂ τ z) :
    Laplacian.laplacian (F ∘ τ) z =
      Complex.normSq (deriv τ z) • Laplacian.laplacian F (τ z) := by
  have hτ₂ : ContDiffAt ℝ 2 τ z := hτ.harmonicAt.1
  have hfirst (v : ℂ) : fderiv ℝ τ z v=v*deriv τ z := by
    have he := congrArg (fun L : ℂ →L[ℝ] ℂ => L v)
      ((hτ.differentiableAt.hasDerivAt.hasFDerivAt.restrictScalars ℝ).fderiv)
    exact he
  have hzero : fderiv ℝ (fderiv ℝ τ) z 1 1+
      fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I=0 := by
    simpa only [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
      iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one,Pi.zero_apply] using
      hτ.harmonicAt.2.eq_of_nhds
  have hzero' : fderiv ℝ F (τ z) (fderiv ℝ (fderiv ℝ τ) z 1 1)+
      fderiv ℝ F (τ z) (fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I)=0 := by
    rw [←map_add,hzero,map_zero]
  rw [InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane,
    InnerProductSpace.laplacian_eq_iteratedFDeriv_complexPlane]
  simp only [iteratedFDeriv_two_apply,Matrix.cons_val_zero,Matrix.cons_val_one]
  rw [second_fderiv_comp F τ z 1 1 hF hτ₂,
    second_fderiv_comp F τ z Complex.I Complex.I hF hτ₂]
  simp only [hfirst,one_mul,mul_comm Complex.I (deriv τ z)]
  have htrace := real_bilinear_complex_trace (fderiv ℝ (fderiv ℝ F) (τ z)) (deriv τ z)
  calc
    _ = (fderiv ℝ (fderiv ℝ F) (τ z) (deriv τ z) (deriv τ z)+
        fderiv ℝ (fderiv ℝ F) (τ z) (deriv τ z*Complex.I) (deriv τ z*Complex.I)) +
        (fderiv ℝ F (τ z) (fderiv ℝ (fderiv ℝ τ) z 1 1)+
          fderiv ℝ F (τ z) (fderiv ℝ (fderiv ℝ τ) z Complex.I Complex.I)) := by abel
    _ = _ := by rw [htrace,hzero',add_zero]

end WP.V5.Stage1.MarkedQuotientTransport
