import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.CylinderSameSideRadialDerivative
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.FreeResolventKernelRadialDerivative

/-! True same-side Green terms in the physical area coordinate. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Spectral.SchulzeExact

/-- The first derivative of one original period component on this
physical transition. -/
def sameSideCylinderNormalTerm (z : ℂ) (ell a b ξ : ℝ) : ℂ :=
  ((deriv (fun x => sameSideCylinderDisplacement ell x b ξ) a : ℝ) : ℂ) *
    deriv (freeHyperbolicResolventKernel z) (sameSideCylinderDisplacement ell a b ξ)

end WP.V5.Spectral.SchulzeExact
