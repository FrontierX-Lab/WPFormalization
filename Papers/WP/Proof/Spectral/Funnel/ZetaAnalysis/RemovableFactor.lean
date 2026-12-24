import Papers.WP.Proof.Spectral.Funnel.ZetaAnalysis.DoubleSeries
import Mathlib.Analysis.Complex.RemovableSingularity

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
namespace WP.V5.Spectral.ModelZeta
open Complex Set Filter
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.Next
open scoped _root_.Topology

/-- The exact model critical exponent; this is not a freely supplied branch. -/
def modelExponent (s : ℝ) : ℝ := heckeExponent (2*Real.cosh (s/4))

lemma spectral_factor_eq_poles (s : ℝ) (z : ℂ) :
    spectralFactor s z=(z-(modelExponent s:ℂ))*(z-(1-(modelExponent s:ℂ))) := by
  unfold spectralFactor modelEnergy modelExponent
  push_cast
  ring

lemma spectral_factor_hasDerivAt (s : ℝ) (z : ℂ) :
    HasDerivAt (spectralFactor s) (2*z-1) z := by
  have h := (hasDerivAt_const z (modelEnergy s:ℂ)).sub
    ((hasDerivAt_id z).mul ((hasDerivAt_const z (1:ℂ)).sub (hasDerivAt_id z)))
  convert h using 1 <;> first | rfl | (simp only [Pi.sub_apply,id_eq];ring)

lemma spectral_factor_at_exponent (s : ℝ) : spectralFactor s (modelExponent s)=0 := by
  rw [spectral_factor_eq_poles]
  simp

/-- Source pole decomposition with the exact derivative/orientation factor. -/
lemma spectral_resolvent_poles (s : ℝ) (z : ℂ)
    (h1 : z≠(modelExponent s:ℂ)) (h2 : z≠1-(modelExponent s:ℂ)) :
    (2*z-1)/spectralFactor s z=
      1/(z-(modelExponent s:ℂ))+1/(z-(1-(modelExponent s:ℂ))) := by
  rw [spectral_factor_eq_poles]
  field_simp [sub_ne_zero.mpr h1,sub_ne_zero.mpr h2]
  ring

/-- Constructed removable value, using dslope at the TRUE model exponent.
No independent regularized function or lower/upper bound is a source field. -/
def regularizedZeta (Z : ℂ→ℂ) (s : ℝ) (z : ℂ) : ℂ :=
  dslope Z (modelExponent s:ℂ) z/
    (waistFactor s z*(z-(1-(modelExponent s:ℂ))))

lemma mirror_pole_ne (s : ℝ) (hd : 1 / 2 < modelExponent s) (z : ℂ)
    (hz : z∈rightHalfPlane (1/2)) : z≠1-(modelExponent s:ℂ) := by
  intro he
  have h := congrArg Complex.re he
  simp only [Complex.sub_re,Complex.one_re,Complex.ofReal_re] at h
  have hzr : 1/2<z.re := hz
  linarith

lemma regularized_zeta_at_exponent (Z : ℂ→ℂ) (s : ℝ) :
    regularizedZeta Z s (modelExponent s)=
      deriv Z (modelExponent s)/(waistFactor s (modelExponent s)*(2*(modelExponent s:ℂ)-1)) := by
  unfold regularizedZeta
  rw [dslope_same]
  congr 2
  ring

/-- Away from the cancelled pole the constructed function is EXACTLY the
paper quotient; its actual value at the pole is the derivative ratio above. -/
lemma regularized_zeta_eq_quotient (Z : ℂ→ℂ) (s : ℝ)
    (hZ : Z (modelExponent s)=0) (z : ℂ) (hne : z≠(modelExponent s:ℂ)) :
    regularizedZeta Z s z=Z z/(waistFactor s z*spectralFactor s z) := by
  have hlin : (z-(modelExponent s:ℂ))*dslope Z (modelExponent s:ℂ) z=Z z := by
    simpa only [smul_eq_mul,hZ,sub_zero] using sub_smul_dslope Z (modelExponent s:ℂ) z
  unfold regularizedZeta
  rw [spectral_factor_eq_poles]
  calc
    _ = ((z-(modelExponent s:ℂ))*dslope Z (modelExponent s:ℂ) z)/
        (waistFactor s z*((z-(modelExponent s:ℂ))*(z-(1-(modelExponent s:ℂ))))) := by
      rw [show waistFactor s z*((z-(modelExponent s:ℂ))*(z-(1-(modelExponent s:ℂ))))=
        (z-(modelExponent s:ℂ))*(waistFactor s z*(z-(1-(modelExponent s:ℂ)))) by ring]
      exact (mul_div_mul_left _ _ (sub_ne_zero.mpr hne)).symm
    _ = _ := by rw [hlin]

/-- This records why a literal totalized0/0 is NOT the regularized function. -/
lemma naive_quotient_at_exponent (Z : ℂ→ℂ) (s : ℝ) (hZ : Z (modelExponent s)=0) :
    Z (modelExponent s)/(waistFactor s (modelExponent s)*spectralFactor s (modelExponent s))=0 := by
  rw [hZ,zero_div]

lemma regularized_zeta_differentiableOn (Z : ℂ→ℂ) (s : ℝ) (hs : 0<s)
    (hd : 1 / 2 < modelExponent s) (hZ : DifferentiableOn ℂ Z (rightHalfPlane (1/2))) :
    DifferentiableOn ℂ (regularizedZeta Z s) (rightHalfPlane (1/2)) := by
  have hpoint : (modelExponent s:ℂ)∈rightHalfPlane (1/2) := hd
  have hds := (Complex.differentiableOn_dslope ((rightHalfPlane_isOpen (1/2)).mem_nhds hpoint)).mpr hZ
  have hsub : rightHalfPlane (1/2)⊆rightHalfPlane 0 := by
    intro z hz
    change 0<z.re
    have h : 1/2<z.re := hz
    linarith
  exact hds.div (((waist_factor_differentiableOn s hs).mono hsub).mul (by fun_prop))
    (fun z hz=>mul_ne_zero (waist_factor_ne_zero s hs z (hsub hz))
      (sub_ne_zero.mpr (mirror_pole_ne s hd z hz)))

/-- A simple actual zero and the exact absence of other right-half-plane
zeros yield a genuine holomorphic zero-free regularization. These are the
precise fixed-surface divisor inputs, not an assumed regularization bound. -/
theorem regularized_zeta_analytic_nonzero (Z : ℂ→ℂ) (s : ℝ) (hs : 0<s)
    (hd : 1 / 2 < modelExponent s) (hZ : DifferentiableOn ℂ Z (rightHalfPlane (1/2)))
    (hzero : Z (modelExponent s)=0) (hsimple : deriv Z (modelExponent s)≠0)
    (hother : ∀z∈rightHalfPlane (1/2),z≠(modelExponent s:ℂ)→Z z≠0) :
    AnalyticOnNhd ℂ (regularizedZeta Z s) (rightHalfPlane (1/2)) ∧
      ∀z∈rightHalfPlane (1/2),regularizedZeta Z s z≠0 := by
  refine ⟨(regularized_zeta_differentiableOn Z s hs hd hZ).analyticOnNhd
    (rightHalfPlane_isOpen (1/2)),?_⟩
  intro z hz
  have hzr : 0<z.re := by have h : 1/2<z.re := hz;linarith
  have hD := waist_factor_ne_zero s hs z hzr
  by_cases he : z=(modelExponent s:ℂ)
  · subst z
    rw [regularized_zeta_at_exponent]
    apply div_ne_zero hsimple
    apply mul_ne_zero hD
    have hm := mirror_pole_ne s hd (modelExponent s) hz
    have hne : (modelExponent s:ℂ)-(1-(modelExponent s:ℂ))≠0 := sub_ne_zero.mpr hm
    convert hne using 1
    ring
  · rw [regularized_zeta_eq_quotient Z s hzero z he]
    apply div_ne_zero (hother z hz he)
    rw [spectral_factor_eq_poles]
    exact mul_ne_zero hD (mul_ne_zero (sub_ne_zero.mpr he)
      (sub_ne_zero.mpr (mirror_pole_ne s hd z hz)))

/-- The error is the logarithmic derivative of the CONSTRUCTED removable
function. It is not independently chosen to force the desired decomposition. -/
def regularizedError (Z : ℂ→ℂ) (s : ℝ) : ℂ→ℂ := logDeriv (regularizedZeta Z s)

lemma regularized_error_analytic (Z : ℂ→ℂ) (s : ℝ) (hs : 0<s)
    (hd : 1 / 2 < modelExponent s) (hZ : DifferentiableOn ℂ Z (rightHalfPlane (1/2)))
    (hzero : Z (modelExponent s)=0) (hsimple : deriv Z (modelExponent s)≠0)
    (hother : ∀z∈rightHalfPlane (1/2),z≠(modelExponent s:ℂ)→Z z≠0) :
    AnalyticOnNhd ℂ (regularizedError Z s) (rightHalfPlane (1/2)) := by
  have h := regularized_zeta_analytic_nonzero Z s hs hd hZ hzero hsimple hother
  exact h.1.deriv.div h.1 h.2

lemma zeta_eq_regularized_product (Z : ℂ→ℂ) (s : ℝ) (hs : 0<s)
    (hd : 1 / 2 < modelExponent s) (hzero : Z (modelExponent s)=0)
    (z : ℂ) (hz : z∈rightHalfPlane (1/2)) :
    Z z=waistFactor s z*spectralFactor s z*regularizedZeta Z s z := by
  by_cases he : z=(modelExponent s:ℂ)
  · subst z
    rw [hzero,spectral_factor_at_exponent,mul_zero,zero_mul]
  · rw [regularized_zeta_eq_quotient Z s hzero z he]
    have hzr : 0<z.re := by have h : 1/2<z.re := hz;linarith
    have hD := waist_factor_ne_zero s hs z hzr
    have hN : spectralFactor s z≠0 := by
      rw [spectral_factor_eq_poles]
      exact mul_ne_zero (sub_ne_zero.mpr he) (sub_ne_zero.mpr (mirror_pole_ne s hd z hz))
    exact (mul_div_cancel₀ (Z z) (mul_ne_zero hD hN)).symm

/-- Exact source zeta logarithmic-derivative decomposition OFF its spectral
pole, with an error holomorphic THROUGH that pole. No vertical-strip growth
bound or finite-area heat formula is used. -/
theorem zeta_logDeriv_decomposition (Z : ℂ→ℂ) (s : ℝ) (hs : 0<s)
    (hd : 1 / 2 < modelExponent s) (hZ : DifferentiableOn ℂ Z (rightHalfPlane (1/2)))
    (hzero : Z (modelExponent s)=0) (hsimple : deriv Z (modelExponent s)≠0)
    (hother : ∀z∈rightHalfPlane (1/2),z≠(modelExponent s:ℂ)→Z z≠0)
    (z : ℂ) (hz : z∈rightHalfPlane (1/2)) (hne : z≠(modelExponent s:ℂ)) :
    logDeriv Z z=(2*z-1)/spectralFactor s z+waistLogSeries s z+regularizedError Z s z := by
  have hR := regularized_zeta_analytic_nonzero Z s hs hd hZ hzero hsimple hother
  have hzr : 0<z.re := by have h : 1/2<z.re := hz;linarith
  have hD := waist_factor_ne_zero s hs z hzr
  have hN : spectralFactor s z≠0 := by
    rw [spectral_factor_eq_poles]
    exact mul_ne_zero (sub_ne_zero.mpr hne) (sub_ne_zero.mpr (mirror_pole_ne s hd z hz))
  have hDd := ((waist_factor_differentiableOn s hs) z hzr).differentiableAt
    ((rightHalfPlane_isOpen 0).mem_nhds hzr)
  have hNd := (spectral_factor_hasDerivAt s z).differentiableAt
  have hRd := (hR.1 z hz).differentiableAt
  have heq : Z=ᶠ[𝓝 z](fun w=>waistFactor s w*spectralFactor s w*regularizedZeta Z s w) := by
    filter_upwards [(rightHalfPlane_isOpen (1/2)).mem_nhds hz] with w hw
    exact zeta_eq_regularized_product Z s hs hd hzero w hw
  have houter := logDeriv_fun_mul
    (f:=fun w=>waistFactor s w*spectralFactor s w) (g:=regularizedZeta Z s) z
    (mul_ne_zero hD hN) (hR.2 z hz) (hDd.mul hNd) hRd
  have hinner := logDeriv_fun_mul (f:=waistFactor s) (g:=spectralFactor s) z hD hN hDd hNd
  rw [(logDeriv_congr_nhds heq).self_of_nhds,houter,hinner,
    waist_logDeriv_eq_source_series s hs z hzr]
  change waistLogSeries s z+logDeriv (spectralFactor s) z+regularizedError Z s z=_
  rw [logDeriv_apply,(spectral_factor_hasDerivAt s z).deriv]
  ring

end WP.V5.Spectral.ModelZeta
