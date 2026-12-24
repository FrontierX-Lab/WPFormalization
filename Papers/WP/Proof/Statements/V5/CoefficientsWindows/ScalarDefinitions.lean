import Papers.WP.Proof.Spectral.RegularizedHeatSource.PlaneFermiEvaluation
import Papers.WP.Proof.Coefficients.V5CuspEndpointScales.Complete
import Papers.WP.Proof.Coefficients.V5SimpleWaistBounds.Cutoff
import Papers.WP.Proof.JT.Abel
import Papers.WP.Proof.Statements.UniformSaddle

/-! Domain-specific scalar definitions independent of an unavailable surface
Laplacian/scattering representation. They are genuine formulas, not arbitrary
functions standing in for geometric data. Heat kernels alone are only a partial
match for the full orbital-family target 19.10. -/
set_option autoImplicit false
noncomputable section
namespace WP.Task2.CoefficientsWindows
open Set Filter MeasureTheory Asymptotics
open scoped Topology

-- Proposed ID: v5:def:positive-simple-waist-weight.
-- Proposed ID: v5:claim:simple-logarithmic-repetition-bound.
theorem simple_waist_logarithmic_bound (H : ℝ → ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) H) (hsupport : HasCompactSupport H)
    (heven : ∀ x : ℝ, H (-x)=H x) :
    ∃ C : ℝ, 0<C ∧ ∀ L∈Ioc (0 : ℝ) 1,
      |simpleWaistWeight H L| ≤ C*(1+|Real.log L|) := by
  exact WP.V5.CoefficientsVolume.SimpleWaist.simple_waist_logarithmic_bound_proof H hsmooth hsupport heven

/-- Its integrated L dL cutoff bound retains the exact d² logarithmic order. -/
theorem simple_waist_integrated_cutoff (H : ℝ → ℝ)
    (hsmooth : ContDiff ℝ (⊤ : ℕ∞) H) (hsupport : HasCompactSupport H)
    (heven : ∀ x : ℝ, H (-x)=H x) :
    ∃ C : ℝ, 0<C ∧ ∀ d∈Ioc (0 : ℝ) 1,
      (∫ L in (0 : ℝ)..d, L*|simpleWaistWeight H L|) ≤
        C*d^2*(1+|Real.log d|) := by
  exact WP.V5.CoefficientsVolume.SimpleWaist.simple_waist_integrated_cutoff_proof H hsmooth hsupport heven

/-- The unshifted geodesic heat kernel. For Re z>0, the principal square root
is the branch positive at positive real z. Partial component of 19.10 only. -/
def geodesicHeatKernel (z : ℂ) (u : ℝ) : ℂ :=
  Complex.exp (-z/4-(u : ℂ)^2/(4*z))/Complex.sqrt (4*(Real.pi : ℂ)*z)

-- Proposed ID: v5:ext:hyperbolic-plane-mellin.
/-- Analytic continuation is an existence theorem tied to the actual Mellin
integral on its initial half-plane. The literal continuation and its exact
normalization at zero are verified by the scalar proof. -/
theorem hyperbolic_plane_mellin_density :
    ∃ U : Set ℂ, IsOpen U ∧ IsPreconnected U ∧ (0 : ℂ)∈U ∧ (1 : ℂ)∉U ∧
      {w : ℂ | 1<w.re}⊆U ∧ ∃ ζ : ℂ → ℂ, DifferentiableOn ℂ ζ U ∧
        (∀ w : ℂ, 1<w.re →
          ζ w=(Complex.Gamma w)⁻¹ *
            ∫ t in Ioi (0 : ℝ), (t : ℂ)^(w-1)*hyperbolicPlaneHeatDensity t) ∧
        -(deriv ζ (0 : ℂ)).re=hyperbolicPlaneDeterminantDensity :=
  WP.V5.Stage1.RegularizedHeat.hyperbolic_plane_mellin_density_proved


-- Proposed ID: v5:eq:cusp-endpoint-scales.
/-- The scale is tied to the original exact parent saddle. The hypotheses
allow arbitrary rates of approach to xc and are required only eventually. -/
theorem cusp_parent_endpoint_scales (gs ns : ℕ → ℕ) (xs : ℕ → ℝ)
    (hg : Tendsto gs atTop atTop)
    (hdensity : Tendsto (fun j => (ns j : ℝ)/(gs j : ℝ)) atTop atTop)
    (hx : ∀ᶠ j in atTop, xs j∈Ioo (0 : ℝ) xCritical ∧
      (2*(gs j : ℝ)-1)*Psi (xs j)=(ns j : ℝ)-1) :
    Tendsto (fun j => (1-xs j/xCritical)/(5*(gs j : ℝ)/(2*(ns j : ℝ))))
      atTop (𝓝 1) ∧
    ((fun j => r (inverseY (xs j))) =O[atTop]
      (fun j => Real.rpow (1-xs j/xCritical) (1/2 : ℝ))) ∧
    ((fun j => Real.rpow (1-xs j/xCritical) (1/2 : ℝ)) =O[atTop]
      (fun j => r (inverseY (xs j)))) ∧
    ((fun j => Z (inverseY (xs j))) =O[atTop]
      (fun j => Real.rpow (1-xs j/xCritical) (5/4 : ℝ))) ∧
    ((fun j => Real.rpow (1-xs j/xCritical) (5/4 : ℝ)) =O[atTop]
      (fun j => Z (inverseY (xs j)))) := by
  exact WP.V5.Stage1.CuspEndpoint.cusp_parent_endpoint_scales_proved gs ns xs hg hdensity hx

end WP.Task2.CoefficientsWindows
