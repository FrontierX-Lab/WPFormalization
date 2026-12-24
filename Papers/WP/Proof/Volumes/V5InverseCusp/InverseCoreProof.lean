import Papers.WP.Proof.Volumes.CriticalModelLens
import Papers.WP.Proof.Volumes.PlanarInverse

/-! The available actual inverse-cusp components, including strict positivity
of every positive Taylor coefficient. The full compound still requires an
exact-radius proof, the order-one Bessel product and the Lagrange identity. -/
noncomputable section
namespace WP.V5.Stage1.EasyNumerical
open WP Set Filter
open scoped Topology

/-- Strict positivity follows from the original genus-zero amplitudes;
nonnegative jets alone are not silently strengthened. -/
theorem planar_inverse_coeff_pos (P : PsiTheory) (k : ℕ) (hk : 1 ≤ k) :
    0 < realCoeff (PositiveConvolution.planarInverse P) k := by
  have hs : Stable 0 (k+2) := by unfold Stable; omega
  have hpos := shifted_zero_pos_nonempty P 0 (k+2) (by omega) hs 0 ⟨le_rfl,y₀_pos⟩
  have heq : realCoeff (PositiveConvolution.planarInverse P) k =
      shifted P 0 (List.replicate (k+2) 0) 0/(k.factorial:ℝ) := by
    change (iteratedDeriv k (iteratedDeriv 2 (Phi P 0)) 0/(k.factorial:ℂ)).re = _
    rw [Analysis.iteratedDeriv_iteratedDeriv_eq,PositiveConvolution.Phi_iteratedDeriv_zero]
    rw [←Complex.ofReal_natCast,←Complex.ofReal_div,Complex.ofReal_re]
  rw [heq]
  exact div_pos hpos (by positivity)

/-- The actual zero value, inverse equation, strict positive coefficients,
whole-disk Taylor convergence and composed inverse-kernel analyticity. -/
theorem inverse_cusp_core_proved (P : PsiTheory) :
    PositiveConvolution.planarInverse P 0 = 0 ∧
    (∀ z : ℂ, ‖z‖ < xCritical → X (PositiveConvolution.planarInverse P z) = z) ∧
    (∀ k : ℕ, 1 ≤ k → 0 < realCoeff (PositiveConvolution.planarInverse P) k) ∧
    (∀ z : ℂ, ‖z‖ < xCritical →
      HasSum (fun k : ℕ => WP.coeff (PositiveConvolution.planarInverse P) k*z^k)
        (PositiveConvolution.planarInverse P z)) ∧
    (∀ l : ℕ, ∀ z : ℂ, ‖z‖ < xCritical →
      AnalyticAt ℂ (fun w => WP.Analysis.kInverseCoeff l (PositiveConvolution.planarInverse P w)) z) := by
  refine ⟨PositiveConvolution.planarInverse_zero P,
    fun z hz => PositiveConvolution.X_planarInverse_eq P z hz,
    planar_inverse_coeff_pos P,?_,?_⟩
  · intro z hz
    exact PositiveConvolution.analytic_ball_hasSum _ xCritical Analysis.xCritical_pos_parameter
      (PositiveConvolution.planarInverse_analyticAt P) z hz
  · intro l z hz
    exact (Analysis.kInverseCoeff_analyticAt l _
      (PositiveConvolution.derivX_planarInverse_ne_zero P z hz)).comp
      (PositiveConvolution.planarInverse_analyticAt P z hz)

end WP.V5.Stage1.EasyNumerical
