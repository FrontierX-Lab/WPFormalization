import Papers.WP.Proof.RandomGeometry.V5BCNative.AnalyticClosure.ActualBesselBounds
import Papers.WP.Proof.RandomGeometry.V5BCNative.Coefficients.MarkedAngleEquation

/-! OWN critical Volterra identity extracted from the already proved entire
Bessel convolution at the SAME actual critical parameter. No probability or
MarkovSource assumption occurs. -/
noncomputable section
set_option autoImplicit false
namespace WP.V5.Brownian.StationaryAnalytic
open WP WP.Analysis Set Filter MeasureTheory
open WP.V5.Brownian.BC.CoefficientRoot
open scoped Topology

lemma actual_Fcrit_trace (θ:ℝ) :
    (markedEntire θ (WP.V5.BC.criticalZ:ℂ)).re=Fcrit θ := by
  rw [markedEntire_critical,Complex.ofReal_re,criticalF_eq_native]

lemma actual_Fcrit_hasDerivAt_explicit (θ:ℝ) :
    HasDerivAt Fcrit
      ((-2*(θ:ℂ)*(WP.V5.BC.criticalZ:ℂ)^2*
        iteratedDeriv 3 WP.X ((θ:ℂ)^2*(WP.V5.BC.criticalZ:ℂ))).re) θ := by
  have hd:=Complex.reCLM.hasFDerivAt.comp_hasDerivAt θ
    (markedAngle_hasDerivAt (WP.V5.BC.criticalZ:ℂ) θ)
  have he:(fun t:ℝ=>(markedEntire t (WP.V5.BC.criticalZ:ℂ)).re)=Fcrit:=funext actual_Fcrit_trace
  change HasDerivAt (fun t:ℝ=>(markedEntire t (WP.V5.BC.criticalZ:ℂ)).re) _ θ at hd
  rwa [he] at hd

lemma actual_Fcrit_convolution (θ:ℝ) (hθ:0≤θ) :
    (∫ t:ℝ in 0..θ,Fcrit t*Fcrit (θ-t))=
      (2*(θ:ℂ)*(WP.V5.BC.criticalZ:ℂ)^2*
        iteratedDeriv 3 WP.X ((θ:ℂ)^2*(WP.V5.BC.criticalZ:ℂ))).re := by
  have h:=actual_marked_volterra_convolution (WP.V5.BC.criticalZ:ℂ) θ hθ
  simp_rw [markedEntire_critical,criticalF_eq_native,←Complex.ofReal_mul] at h
  rw [intervalIntegral.integral_ofReal] at h
  have hr:=congrArg Complex.re h
  simpa only [Complex.ofReal_re] using hr

lemma actual_Fcrit_hasDerivAt_volterra (θ:ℝ) (hθ:0≤θ) :
    HasDerivAt Fcrit (-(∫ t:ℝ in 0..θ,Fcrit t*Fcrit (θ-t))) θ := by
  have hd:=actual_Fcrit_hasDerivAt_explicit θ
  have he:-2*(θ:ℂ)*(WP.V5.BC.criticalZ:ℂ)^2*
      iteratedDeriv 3 WP.X ((θ:ℂ)^2*(WP.V5.BC.criticalZ:ℂ))=
      -(2*(θ:ℂ)*(WP.V5.BC.criticalZ:ℂ)^2*
        iteratedDeriv 3 WP.X ((θ:ℂ)^2*(WP.V5.BC.criticalZ:ℂ))) := by ring
  rw [he,Complex.neg_re,←actual_Fcrit_convolution θ hθ] at hd
  exact hd

end WP.V5.Brownian.StationaryAnalytic
