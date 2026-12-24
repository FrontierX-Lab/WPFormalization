import Papers.WP.Proof.Spectral.Funnel.ZetaIntegralSplit.LiteralClosedSplit
import Papers.WP.Proof.Spectral.Huang.ModelCauchy.Complete

/-! Formula (15.17) with the closed spectral bottom and the Poincaré exponent
of the same literal funnel used to construct the zeta function. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
namespace WP.V5.Spectral.ModelCauchy

open MeasureTheory Set CriticalCountProof ShiftedFourier ModelZeta ZetaSplit
open FunnelLaplace FunnelEnergyProof FunnelPingPongProof HeckePoincareProof
open WP.V5.Task2.CriticalMoving.Next

/-- The finite-waist part with the actual closed funnel Laplacian bottom. -/
def literalModelIntegral (S : ℝ) (z : ℂ) : ℂ :=
  ∫ s in Ioc 0 S, literalModelIntegrand z s

theorem literal_model_integral_eq (S : ℝ) (z : ℂ) :
    literalModelIntegral S z = modelIntegral S z := by
  apply setIntegral_congr_fun measurableSet_Ioc
  exact fun s hs => literal_model_integrand_eq z s hs.1

/-- The actual Poincaré exponent inserted into the paper test function. -/
def literalModelPoint (b : HuangBump) (s : Waist) : ℂ :=
  sourceMultiplierF b (surfaceCriticalExponent (sourceParabolicAtWaist s.val s.property) : ℂ)

/-- The paper residue uses the same group as the literal spectral term. -/
def literalResidue (b : HuangBump) (v s : ℝ) : ℂ :=
  if hs : 0 < s then
    (waistWeight s : ℂ) * (literalModelPoint b ⟨s, hs⟩ / ((v : ℂ) - literalModelPoint b ⟨s, hs⟩))
  else 0

theorem literal_residue_eq (b : HuangBump) (v s : ℝ) (hs : 0 < s) :
    literalResidue b v s = (waistWeight s : ℂ) *
      (sourceMultiplierF b (modelExponent s : ℂ) / ((v : ℂ) - sourceMultiplierF b (modelExponent s : ℂ))) := by
  rw [literalResidue, dite_eq_left hs, literalModelPoint, actual_waist_surface_exponent]
  rfl

/-- Paper (15.17) with exact original weight, residue, spectral denominator,
and full vertical contour, on every original `sigma>1` and real `v>F(sigma)`. -/
theorem literal_closed_funnel_model_cauchy (b : HuangBump) (sigma v S : ℝ)
    (hsigma : 1 < sigma) (hS : 0 < S)
    (hv : (sourceMultiplierF b (sigma : ℂ)).re < v) :
    Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ)) /
      ((v : ℂ) - sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ))) *
        literalModelIntegral S ((sigma : ℂ) - Complex.I * (r : ℂ))) ∧
    IntegrableOn (literalResidue b v) (Ioc 0 S) ∧
    ((1 / (2 * Real.pi) : ℝ) : ℂ) * (∫ r : ℝ,
      sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ)) /
        ((v : ℂ) - sourceMultiplierF b ((sigma : ℂ) - Complex.I * (r : ℂ))) *
          literalModelIntegral S ((sigma : ℂ) - Complex.I * (r : ℂ))) =
      ∫ s in Ioc 0 S, literalResidue b v s := by
  obtain ⟨hline, hresidue, heq⟩ := source_actual_model_cauchy b sigma v S hsigma hS hv
  simp_rw [literal_model_integral_eq]
  have hpoint : EqOn (literalResidue b v) (fun s : ℝ => (waistWeight s : ℂ) *
      (sourceMultiplierF b (modelExponent s : ℂ) / ((v : ℂ) - sourceMultiplierF b (modelExponent s : ℂ))))
        (Ioc 0 S) := fun s hs => literal_residue_eq b v s hs.1
  exact ⟨hline, hresidue.congr_fun hpoint.symm measurableSet_Ioc,
    heq.trans (setIntegral_congr_fun measurableSet_Ioc hpoint.symm)⟩

end WP.V5.Spectral.ModelCauchy
