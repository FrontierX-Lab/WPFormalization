import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualSourceTarget
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualNegativeHeat
import Papers.WP.Proof.Spectral.RegularizedHeatSource.ActualDigammaGaussian

/-! The actual digamma Gaussian estimate supplies the scalar L1 condition
for the negative continuous-density bound and the original pole dictionary. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane
namespace WP.V5.Stage1.RegularizedHeat.ResidualPoleBound
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.V5.Stage1.RegularizedHeat.ResidualPoleProposal

def digammaHeatMass (t : ℝ) : ℝ :=
  ∫ r : ℝ, Real.exp (-t * spectralEnergy r) * |digammaDensity r|

theorem actual_digamma_heat_integrable
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (t : ℝ) (ht : 0 < t) :
    Integrable (fun r : ℝ => Real.exp (-t * spectralEnergy r) * |digammaDensity r|) := by
  have hn := (actual_selberg_digamma_heat_integrable (t : ℂ) (by simpa only [Complex.ofReal_re])).norm
  change Integrable (fun r : ℝ =>
    ‖Complex.exp (-(t : ℂ) * ((1 / 4 : ℂ) + (r : ℂ) ^ 2)) *
      (digammaDensity r : ℂ)‖) at hn
  convert hn using 1
  funext r
  have he : -(t : ℂ) * ((1 / 4 : ℂ) + (r : ℂ) ^ 2) =
      ((-t * spectralEnergy r : ℝ) : ℂ) := by
    simp only [spectralEnergy]
    push_cast
    rfl
  rw [norm_mul, he, Complex.norm_exp_ofReal, Complex.norm_real, Real.norm_eq_abs]

/-- Conditional OWN consequence of the precisely stated classical target.
The actual pole dictionary is retained. One fixed M/list is chosen before
all t>0; neither the bound nor a classical target inhabitant is supplied as
a field. The residual/topological count and Jordan variation remain OPEN. -/
theorem actual_residual_negative_heat
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (hclassical : ClassicalActualResidualPoleTarget Γ C E) :
    ∃ (M : ℕ) (s : Fin M → ℝ),
      actualPoleDictionary (scatteringDeterminant Γ C E) s ∧
      (∀ j, 1 / 2 < s j ∧ s j ≤ 1) ∧
      ∀ t : ℝ, 0 < t →
        Integrable (fun r : ℝ => Real.exp (-t * spectralEnergy r) *
          max (-actualContinuousDensity Γ C E r) 0) ∧
        (∫ r : ℝ, Real.exp (-t * spectralEnergy r) *
          max (-actualContinuousDensity Γ C E r) 0) ≤
          (M : ℝ) / 2 + (C.count : ℝ) / (2 * Real.pi) * digammaHeatMass t := by
  obtain ⟨M, s, b, Splus, hs, hdict, hb, _hcont, hpos, hdecomp⟩ := hclassical hE hf
  refine ⟨M, s, hdict, hs, ?_⟩
  intro t ht
  exact actual_negative_density_heat_bound Γ C E hE hf M (fun j => s j - 1 / 2)
    (fun j => sub_pos.mpr (hs j).1) b hb Splus hpos hdecomp t ht.le
    (actual_digamma_heat_integrable Γ C E hG hE hf t ht)

end WP.V5.Stage1.RegularizedHeat.ResidualPoleBound
