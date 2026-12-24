import Papers.WP.Proof.External.SpecialFunctions
import Papers.WP.Proof.External.GammaLaplaceDefinition
import Papers.WP.Proof.Analysis.GammaLaplaceProof

/-! SF-BINET: exact positive-real shifted log-Gamma Laplace formula.
This is the integrated classical consequence of NIST DLMF 5.9.12
(https://dlmf.nist.gov/5.9.E12), Frullani's logarithm integral, the fundamental
theorem for log Gamma and absolutely convergent Fubini on the finite shift
interval. It is not a verbatim DLMF formula. Parent and independent review
check the joint cancellation near zero, the positive-real domain and the
normalization. The Lean proof uses the exact unit-step recurrence, Frullani
integration and independently established zero limits for both expressions.
No Taylor coefficient, truncation order, Gevrey bound or WP quantity appears
in this input; those remain local proof obligations. -/
noncomputable section
namespace WP.External

@[blueprint "ext:stirling"]
theorem log_gamma_ratio_laplace (h a : ℝ) (hh : 0<h) (ha : 0<a) :
    MeasureTheory.IntegrableOn (fun t : ℝ => Real.exp (-h*t)*gammaLogRatioKernel a t)
      (Set.Ioi 0) ∧
      Real.log (Real.Gamma (h+a))-Real.log (Real.Gamma h)-a*Real.log h=
        ∫ t in Set.Ioi (0:ℝ),Real.exp (-h*t)*gammaLogRatioKernel a t := by
  exact WP.Analysis.log_gamma_ratio_laplace_proved h a hh ha

end WP.External
