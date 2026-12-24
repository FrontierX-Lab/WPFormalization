import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ResidualActualHeat
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.Complete

/-! The fixed actual Radon pair's negative component, not a silently
identified Jordan negative measure. The implementation-valued lemma is
INFO; a clean existential source consumer is added after this computation. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal
namespace WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open WP.V5.Stage1.RegularizedHeat.SignedIntegrals
open WP.V5.Stage1.RegularizedHeat.ResidualPoleBound

lemma real_heat_norm (t x : ℝ) : ‖heatTest (t : ℂ) x‖ = Real.exp (-t * x) := by
  have he : -(t : ℂ) * (x : ℂ) = ((-t * x : ℝ) : ℂ) := by push_cast; rfl
  unfold heatTest
  rw [he, Complex.norm_exp_ofReal]

theorem actual_negative_pair_heat_identity
    (Γ : Subgroup SL(2, ℝ)) [hdiscrete : DiscreteTopology Γ] [hfree : IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure) =
      (∫ r : ℝ, Real.exp (-t * spectralEnergy r) *
        max (-actualContinuousDensity Γ C E r) 0) +
      (-actualThreshold Γ C E) * Real.exp (-t / 4) := by
  let F : ℝ → ℝ := fun x => Real.exp (-t * x)
  have hF : Continuous F := Real.continuous_exp.comp (continuous_const.mul continuous_id)
  have hpair : Integrable F (actualSignedRadonPair Γ C E hG hE hf).2.toMeasure := by
    simpa only [real_heat_norm] using
      ((actual_pair_heat_integrable Γ C E hG hE hf (t : ℂ) (by
        simpa only [Complex.ofReal_re] using ht)).2.norm)
  let d := actualContinuousDensity Γ C E
  have hd := actualContinuousDensity_continuous Γ C E hE hf
  let pn := densityEnergyRadon (fun r => max (-d r) 0) (hd.neg.max continuous_const)
  let c := Real.toNNReal (-actualThreshold Γ C E)
  let atom : Measure ℝ := c • Measure.dirac (1 / 4 : ℝ)
  change Integrable F (pn.toMeasure + atom) at hpair
  have hpn := hpair.left_of_add_measure
  have hatom := hpair.right_of_add_measure
  have hsign : 0 ≤ -actualThreshold Γ C E :=
    neg_nonneg.mpr (CriticalScattering.actual_threshold_atom_reality_and_bounds Γ C E hE hf).2.2
  have hc : (c : ℝ) = -actualThreshold Γ C E := Real.coe_toNNReal _ hsign
  have hatomInt : (∫ x : ℝ, F x ∂atom) =
      (-actualThreshold Γ C E) * Real.exp (-t / 4) := by
    simp only [atom, integral_smul_nnreal_measure, integral_dirac,
      NNReal.smul_def, smul_eq_mul, hc, F]
    congr 2
    ring
  have hpInt : (∫ x : ℝ, F x ∂pn.toMeasure) =
      ∫ r : ℝ, Real.exp (-t * spectralEnergy r) * max (-d r) 0 := by
    calc
      _ = ∫ r : ℝ, max (-d r) 0 • F (spectralEnergy r) :=
        densityEnergy_integral _ (hd.neg.max continuous_const)
          (fun r => le_max_right _ _) F hF
      _ = _ := by
        apply integral_congr_ae
        filter_upwards [] with r
        simp only [smul_eq_mul, F]
        ring
  rw [(actualNNReal_integrals_embed Γ C E hG hE hf F hF).2]
  change (∫ x : ℝ, F x ∂(pn.toMeasure + atom)) = _
  rw [integral_add_measure hpn hatom, hpInt, hatomInt]

end WP.V5.Stage1.RegularizedHeat.NegativeRepresentative
