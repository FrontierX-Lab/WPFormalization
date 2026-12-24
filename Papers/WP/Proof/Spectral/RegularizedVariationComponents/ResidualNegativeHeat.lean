import Papers.WP.Proof.Spectral.ActualSignedRadon.Density
import Papers.WP.Proof.Spectral.ActualSignedRadon.Energy
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.PoleKernel

/-! OWN consumption of the classical residual decomposition, on the actual
continuous spectral density. The decomposition remains an explicit OPEN
classical input, never replaced by the desired negative/total variation
bound. All residual widths are allowed, uniformly as they approach zero. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane BigOperators
namespace WP.V5.Stage1.RegularizedHeat.ResidualPoleBound
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.V5.Stage1.RegularizedVariation

def digammaDensity (r : ℝ) : ℝ :=
  (deriv Complex.Gamma (1 + (r : ℂ) * Complex.I) /
    Complex.Gamma (1 + (r : ℂ) * Complex.I)).re + Real.log 2

theorem actual_negative_density_le
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (M : ℕ) (d : Fin M → ℝ) (hd : ∀ j, 0 < d j)
    (b : ℝ) (hb : 1 ≤ b) (Splus : ℝ → ℝ) (hpos : ∀ r, 0 ≤ Splus r)
    (hdecomp : ∀ r : ℝ,
      -(deriv (scatteringDeterminant Γ C E) ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) /
        scatteringDeterminant Γ C E ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)).re =
      2 * Real.log b + Splus r - ∑ j : Fin M, 2 * d j / ((d j) ^ 2 + r ^ 2))
    (r : ℝ) :
    max (-actualContinuousDensity Γ C E r) 0 ≤
      (1 / (4 * Real.pi)) * (∑ j : Fin M, 2 * d j / ((d j) ^ 2 + r ^ 2)) +
        (C.count : ℝ) / (2 * Real.pi) * |digammaDensity r| := by
  have hk : 0 ≤ ∑ j : Fin M, 2 * d j / ((d j) ^ 2 + r ^ 2) :=
    Finset.sum_nonneg (fun j _ => pole_kernel_nonnegative (d j) (hd j) r)
  have hpi : 0 ≤ 1 / (4 * Real.pi) := by positivity
  have hn : 0 ≤ (C.count : ℝ) / (2 * Real.pi) := by positivity
  have hb0 : 0 ≤ Real.log b := Real.log_nonneg hb
  have hs0 := hpos r
  have he := hdecomp r
  have hψ := mul_le_mul_of_nonneg_left (neg_le_abs (digammaDensity r)) hn
  have hz : 0 ≤ (1 / (4 * Real.pi)) * (2 * Real.log b + Splus r) :=
    mul_nonneg hpi (by positivity)
  apply max_le
  · unfold actualContinuousDensity
    change -(-(1 / (4 * Real.pi)) * _ +
      (C.count : ℝ) / (2 * Real.pi) * digammaDensity r) ≤ _
    nlinarith
  · exact add_nonneg (mul_nonneg hpi hk) (mul_nonneg hn (abs_nonneg _))

/-- The negative continuous density has a true integrated heat bound. This
is a consequence of the precise classical decomposition, not an input
variation estimate. It does not assert the remaining actual pole-count or
Jordan-negative-measure identification. -/
theorem actual_negative_density_heat_bound
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (M : ℕ) (d : Fin M → ℝ) (hd : ∀ j, 0 < d j)
    (b : ℝ) (hb : 1 ≤ b) (Splus : ℝ → ℝ) (hpos : ∀ r, 0 ≤ Splus r)
    (hdecomp : ∀ r : ℝ,
      -(deriv (scatteringDeterminant Γ C E) ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) /
        scatteringDeterminant Γ C E ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)).re =
      2 * Real.log b + Splus r - ∑ j : Fin M, 2 * d j / ((d j) ^ 2 + r ^ 2))
    (t : ℝ) (ht : 0 ≤ t)
    (hpsi : Integrable (fun r : ℝ => Real.exp (-t * spectralEnergy r) * |digammaDensity r|)) :
    Integrable (fun r : ℝ => Real.exp (-t * spectralEnergy r) *
      max (-actualContinuousDensity Γ C E r) 0) ∧
    (∫ r : ℝ, Real.exp (-t * spectralEnergy r) * max (-actualContinuousDensity Γ C E r) 0) ≤
      (M : ℝ) / 2 + (C.count : ℝ) / (2 * Real.pi) *
        (∫ r : ℝ, Real.exp (-t * spectralEnergy r) * |digammaDensity r|) := by
  let w : ℝ → ℝ := fun r => Real.exp (-t * spectralEnergy r)
  let K : ℝ → ℝ := fun r => ∑ j : Fin M, 2 * d j / ((d j) ^ 2 + r ^ 2)
  let a : ℝ := 1 / (4 * Real.pi)
  let n : ℝ := (C.count : ℝ) / (2 * Real.pi)
  have ha : 0 ≤ a := by dsimp [a]; positivity
  have hwp := finite_heat_weighted_pole_bound M d hd t ht
  change Integrable (fun r => w r * K r) ∧
    (∫ r : ℝ, w r * K r) ≤ 2 * Real.pi * (M : ℝ) at hwp
  have hi : Integrable (fun r => a * (w r * K r) + n * (w r * |digammaDensity r|)) :=
    (hwp.1.const_mul a).add (hpsi.const_mul n)
  have hbound (r : ℝ) : w r * max (-actualContinuousDensity Γ C E r) 0 ≤
      a * (w r * K r) + n * (w r * |digammaDensity r|) := by
    have h := mul_le_mul_of_nonneg_left
      (actual_negative_density_le Γ C E M d hd b hb Splus hpos hdecomp r)
      (Real.exp_pos (-t * spectralEnergy r)).le
    change w r * _ ≤ _ at h
    dsimp only [a, n, K]
    nlinarith
  have hminor : Integrable (fun r => w r * max (-actualContinuousDensity Γ C E r) 0) := by
    apply hi.mono'
    · have hw : Continuous w := Real.continuous_exp.comp
        (continuous_const.mul spectralEnergy_continuous)
      exact (hw.mul ((actualContinuousDensity_continuous Γ C E hE hf).neg.max
        continuous_const)).aestronglyMeasurable
    · exact Filter.Eventually.of_forall (fun r => by
        rw [Real.norm_of_nonneg (mul_nonneg (Real.exp_pos (-t * spectralEnergy r)).le
          (le_max_right _ _))]
        exact hbound r)
  refine ⟨hminor, ?_⟩
  calc
    _ ≤ ∫ r : ℝ, a * (w r * K r) + n * (w r * |digammaDensity r|) :=
      integral_mono hminor hi hbound
    _ = a * (∫ r : ℝ, w r * K r) + n * (∫ r : ℝ, w r * |digammaDensity r|) := by
      rw [integral_add (hwp.1.const_mul a) (hpsi.const_mul n),
        integral_const_mul, integral_const_mul]
    _ ≤ a * (2 * Real.pi * (M : ℝ)) + n * (∫ r : ℝ, w r * |digammaDensity r|) :=
      add_le_add (mul_le_mul_of_nonneg_left hwp.2 ha) le_rfl
    _ = _ := by dsimp [a, n, w]; field_simp [Real.pi_ne_zero]; ring

end WP.V5.Stage1.RegularizedHeat.ResidualPoleBound
