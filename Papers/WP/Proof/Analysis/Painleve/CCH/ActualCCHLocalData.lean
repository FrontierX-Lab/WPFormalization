import Papers.WP.Proof.Analysis.Painleve.CCH.NativeBorelLocalForm
import Papers.WP.Proof.Analysis.Painleve.Borel.BorelRayL1

/-! One joint choice of the proved actual Borel local data. All coefficients
and analytic neighborhoods refer literally to the same original slitBorelH. -/
noncomputable section
namespace WP.Analysis.PainleveCCHActual
open PainleveBorel WP.External.PainleveAnalytic Set Metric MeasureTheory

private def actualLocalWitness :
    {p : ℂ × (ℂ → ℂ) × (ℂ → ℂ) × ℝ //
      0 < p.2.2.2 ∧ p.2.2.2 < 1 / 4 ∧
      AnalyticOnNhd ℂ p.2.1 (closedBall (1 : ℂ) (2 * p.2.2.2)) ∧
      AnalyticOnNhd ℂ p.2.2.1 (closedBall (1 : ℂ) (2 * p.2.2.2)) ∧
      p.2.1 1 = 1 ∧ p.1 ≠ 0 ∧
      ∀ z ∈ ball (1 : ℂ) (2 * p.2.2.2), z ∈ borelSlit →
        slitBorelH z = p.1 * (Complex.sqrt (1 - z))⁻¹ * p.2.1 z + p.2.2.1 z} :=
  Classical.choice (by
    obtain ⟨S,α,β,r,h⟩ := slitBorelH_original_local_form
    exact ⟨⟨(S,α,β,r),h⟩⟩)

def actualCCHLocalS : ℂ := actualLocalWitness.val.1
def actualCCHLocalAlpha : ℂ → ℂ := actualLocalWitness.val.2.1
def actualCCHLocalBeta : ℂ → ℂ := actualLocalWitness.val.2.2.1
def actualCCHLocalRadius : ℝ := actualLocalWitness.val.2.2.2

/-- The full original local-form properties come from one joint actual
existential, including both closed analytic neighborhoods and alpha(1)=1. -/
theorem actualCCHLocal_spec :
    0 < actualCCHLocalRadius ∧ actualCCHLocalRadius < 1 / 4 ∧
    AnalyticOnNhd ℂ actualCCHLocalAlpha (closedBall (1 : ℂ) (2 * actualCCHLocalRadius)) ∧
    AnalyticOnNhd ℂ actualCCHLocalBeta (closedBall (1 : ℂ) (2 * actualCCHLocalRadius)) ∧
    actualCCHLocalAlpha 1 = 1 ∧ actualCCHLocalS ≠ 0 ∧
    ∀ z ∈ ball (1 : ℂ) (2 * actualCCHLocalRadius), z ∈ borelSlit →
      slitBorelH z = actualCCHLocalS * (Complex.sqrt (1 - z))⁻¹ * actualCCHLocalAlpha z +
        actualCCHLocalBeta z := actualLocalWitness.property

/-- Actual analytic, fixed-ray L1, and local data are combined without
constructing a partial CCHData or assuming its unfinished limit field. -/
theorem actualCCHBorel_fields :
    AnalyticOnNhd ℂ slitBorelH borelSlit ∧
    (∀ φ : ℝ, 0 < |φ| → |φ| < Real.pi / 2 →
      ∃ b U : ℝ, 0 < b ∧ 0 < U ∧
        IntegrableOn (fun t : ℝ => Real.exp (-b * t) * ‖slitBorelH (ray φ t)‖) (Ioi 0) ∧
        (∫ t : ℝ in Ioi 0, Real.exp (-b * t) * ‖slitBorelH (ray φ t)‖) ≤ U) ∧
    0 < actualCCHLocalRadius ∧ actualCCHLocalRadius < 1 / 4 ∧
    AnalyticOnNhd ℂ actualCCHLocalAlpha (closedBall (1 : ℂ) (2 * actualCCHLocalRadius)) ∧
    AnalyticOnNhd ℂ actualCCHLocalBeta (closedBall (1 : ℂ) (2 * actualCCHLocalRadius)) ∧
    actualCCHLocalAlpha 1 = 1 ∧ actualCCHLocalS ≠ 0 ∧
    ∀ z ∈ ball (1 : ℂ) (2 * actualCCHLocalRadius), z ∈ borelSlit →
      slitBorelH z = actualCCHLocalS * (Complex.sqrt (1 - z))⁻¹ * actualCCHLocalAlpha z +
        actualCCHLocalBeta z :=
  ⟨slitBorelH_analytic,slitBorelH_fixed_ray_L1,actualCCHLocal_spec⟩

end WP.Analysis.PainleveCCHActual
