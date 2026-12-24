import Papers.WP.Proof.Spectral.ActualSignedIntegrals.PointLowSpectrum
import Papers.WP.Proof.Spectral.ActualSignedIntegrals.NNRealCompact
import Papers.WP.Proof.Spectral.OriginalRayleigh.Constant
import Papers.WP.Proof.Spectral.CriticalMatching.FiniteEigenspaceDimension
import Papers.WP.Proof.Spectral.V5FiniteAreaSpectralStatements

/-! The actual regularized spectral measure below the quarter threshold,
including the single constant eigenfunction before normalization. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat.SignedIntegrals

open Set MeasureTheory WP.Geometry.HyperbolicModel
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral
open WP.V5.Stage1.CriticalMatching WP.V5.Spectral.OriginalRayleigh
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.ActualSignedRadon
open scoped MatrixGroups UpperHalfPlane NNReal ENNReal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  [IsFiniteMeasure (ActualPDE.surfaceArea Γ)]
  (hG : GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))

/-- Tests supported strictly below one quarter pair against the actual
regularized measure as against the positive source spectrum, plus the
literal constant term. There is no scattering or parabolic contribution
on this range. -/
theorem actual_signed_regularized_below_quarter
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (F : CompactlySupportedContinuousMap ℝ≥0 ℝ)
    (hF : ∀ t : ℝ≥0, 1/4 ≤ (t : ℝ) → F t = 0) :
    ((∫ x : ℝ≥0, F x ∂actualPositiveEnergyMeasure Γ C E hG) -
      (∫ x : ℝ≥0, F x ∂actualNegativeEnergyMeasure Γ C E)) =
      F 0 + ∫ t : ActualOperator.LowEnergy, F (Real.toNNReal t.val) ∂ActualOperator.lowEnergyMeasure Γ hG := by
  change WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
    (actualNNRealSigned Γ C E hG hE hf) F = _
  have h := (actualNNReal_compact_functional Γ C E hG hE hf F).2
  let f : ℝ → ℝ := fun t => F (Real.toNNReal t)
  have hfc : Continuous f := F.continuous.comp continuous_real_toNNReal
  have hcut (r : ℝ) : F (Real.toNNReal (spectralEnergy r)) = 0 := by
    apply hF
    rw [Real.coe_toNNReal (spectralEnergy r) (by unfold spectralEnergy; positivity)]
    unfold spectralEnergy
    linarith [sq_nonneg r]
  have hq : F (1/4:ℝ≥0) = 0 := hF _ (by norm_num)
  simp_rw [hcut,hq,mul_zero,integral_zero,add_zero] at h
  rw [h]
  let μ := pointSpectralMeasure (ActualOperator.laplacian Γ hG)
  have hnonneg : ∀ᵐ x : ℝ ∂μ, 0 ≤ x := by
    have hA := (measure_eq_zero_iff_ae_notMem.mp (actual_point_negative_zero Γ hG))
    exact hA.mono (fun _ hx => le_of_not_gt hx)
  have hSupport : ∀ᵐ x : ℝ ∂μ, x ∉ Ico 0 (1/4) → f x = 0 := by
    filter_upwards [hnonneg] with x hx hn
    apply hF
    rw [Real.coe_toNNReal x hx]
    exact le_of_not_gt (fun ht => hn ⟨hx,ht⟩)
  have hApprox := setIntegral_eq_integral_of_ae_compl_eq_zero hSupport
  change (∫ x, f x ∂μ) = _
  rw [←hApprox,actual_point_spectrum_restrict_subquarter Γ hG]
  have hpos : Integrable F (actualNNRealPair Γ C E hG hE hf).1.toMeasure :=
    F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport
  have hEmbed := (actualNNRealPair_embed Γ C E hG hE hf).1
  have hfPos : Integrable f (actualSignedRadonPair Γ C E hG hE hf).1.toMeasure := by
    rw [←hEmbed]
    apply (integrable_map_measure hfc.aestronglyMeasurable
      NNReal.continuous_coe.measurable.aemeasurable).mpr
    exact hpos.congr (ae_of_all _ (fun x => by
      change F x = F (Real.toNNReal (x:ℝ))
      rw [Real.toNNReal_coe]))
  have hfPt : Integrable f μ := hfPos.left_of_add_measure
  have hfRes := hfPt.integrableOn (s:=Ico 0 (1/4))
  change Integrable f ((pointSpectralMeasure (ActualOperator.laplacian Γ hG)).restrict (Ico 0 (1/4))) at hfRes
  rw [actual_point_spectrum_restrict_subquarter Γ hG] at hfRes
  rw [integral_add_measure hfRes.left_of_add_measure hfRes.right_of_add_measure,
    integral_dirac, integral_map measurable_subtype_coe.aemeasurable hfc.aestronglyMeasurable]
  simp only [f, Real.toNNReal_zero]

end WP.V5.Stage1.RegularizedHeat.SignedIntegrals
