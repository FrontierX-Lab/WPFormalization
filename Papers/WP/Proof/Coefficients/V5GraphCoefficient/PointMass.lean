import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Products
import Papers.WP.Proof.Coefficients.V5GraphCoefficient.Complexity
import Papers.WP.Proof.Volumes.PointMassProof

set_option autoImplicit false
noncomputable section
namespace WP.V5.Stage1.GraphCoefficient
open Set Filter PositiveConvolution
open scoped Topology BigOperators

/-- Genuine point-mass bound for every literal marked exterior product.
Its constant is shared across every genus allocation and every x<xc. -/
theorem actual_product_point_mass (P : PsiTheory) :
    ∃ C : ℝ, 0 < C ∧ ∀ (b g d : ℕ) (p a : Fin b → ℕ),
      (∀ i, 1 ≤ p i) → (∑ i, a i) = g - d → 2*d + b + 16 ≤ g →
      ∀ x ∈ Ioo (0 : ℝ) xCritical, ∀ j : ℕ,
        realCoeff (exteriorProduct P p a) j * x^j / (exteriorProduct P p a (x : ℂ)).re ≤
          C / Real.sqrt ((complexity g 1 : ℝ) * euler Psi x) := by
  obtain ⟨C,hC,hbound⟩ := point_mass_bound_proof P (1/2) (by norm_num)
  refine ⟨C,hC,?_⟩
  intro b g d p a hp ha hg x hx j
  have hh := allocation_complexity_large p a hp g d ha hg
  have hR := residual_product_real_positive P p a hp x hx
  have hb := hbound (complexity g 1) (exteriorComplexity p a) hh.1 hh.2.1 hh.2.2 x hx
    (exteriorResidual P p a)
    (fun z hz => residual_analyticAt P p a z (by simpa only [Metric.mem_ball,dist_zero_right] using hz))
    ((residual_product_positiveJets P p a hp).coefficient_nonneg)
    hR.1 hR.2 (residual_product_hasSum P p a) j
  have he : (fun z => universalV P z^(exteriorComplexity p a) * exteriorResidual P p a z)
      =ᶠ[𝓝 (0 : ℂ)] exteriorProduct P p a := by
    filter_upwards [Metric.ball_mem_nhds (0 : ℂ) Analysis.xCritical_pos_parameter] with z hz
    exact (product_exact_factorization P p a z (by simpa only [Metric.mem_ball,dist_zero_right] using hz)).symm
  have hc : realCoeff (fun z => universalV P z^(exteriorComplexity p a) * exteriorResidual P p a z) j =
      realCoeff (exteriorProduct P p a) j := by
    rw [realCoeff,realCoeff,coeff,coeff,he.iteratedDeriv_eq]
  rw [hc,← product_exact_factorization P p a (x : ℂ)
    (by simpa only [Complex.norm_real,Real.norm_eq_abs,abs_of_pos hx.1] using hx.2)] at hb
  exact hb

end WP.V5.Stage1.GraphCoefficient
