import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CountedNegativeHeat
import Papers.WP.Proof.Spectral.RegularizedVariationComponents.CuspAtlasCount

/-! A genuine C_c dual bound on the signed quotient. This estimates every
test dominated by the heat weight, using positive representative measures;
it never identifies their sum with Jordan total variation. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal
namespace WP.V5.Stage1.RegularizedHeat.ResidualVariation
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ActualSignedRadon SignedIntegrals ResidualPoleBound NegativeRepresentative

theorem pair_weighted_dual_bound
    (p : WP.Probability.RadonDifferencePair ℝ≥0)
    (F : CompactlySupportedContinuousMap ℝ≥0 ℝ) (w : ℝ≥0 → ℝ)
    (hp : Integrable w p.1.toMeasure) (hn : Integrable w p.2.toMeasure)
    (hF : ∀ x, |F x| ≤ w x) :
    |WP.Probability.radonDifferencePairing ℝ≥0 p F| ≤
      ((∫ x, w x ∂p.1.toMeasure) - ∫ x, w x ∂p.2.toMeasure) +
        2 * ∫ x, w x ∂p.2.toMeasure := by
  have hpos : |∫ x, F x ∂p.1.toMeasure| ≤ ∫ x, w x ∂p.1.toMeasure := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := fun x => F x) hp
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hF x)
  have hneg : |∫ x, F x ∂p.2.toMeasure| ≤ ∫ x, w x ∂p.2.toMeasure := by
    simpa only [Real.norm_eq_abs] using norm_integral_le_of_norm_le (f := fun x => F x) hn
      (Filter.Eventually.of_forall fun x => by simpa only [Real.norm_eq_abs] using hF x)
  unfold WP.Probability.radonDifferencePairing
  calc
    _ ≤ |∫ x, F x ∂p.1.toMeasure| + |∫ x, F x ∂p.2.toMeasure| := abs_sub _ _
    _ ≤ _ := by linarith

lemma digammaHeatMass_nonneg (t : ℝ) : 0 ≤ digammaHeatMass t :=
  integral_nonneg fun _r => mul_nonneg (Real.exp_pos _).le (abs_nonneg _)

/-- This constant depends only on t, before the surface, atlas and tests. -/
def heatVariationConstant (t : ℝ) : ℝ :=
  (4 + 3 / Real.pi * digammaHeatMass t) / (2 * Real.pi)

theorem heatVariationConstant_pos (t : ℝ) : 0 < heatVariationConstant t := by
  unfold heatVariationConstant
  exact div_pos (by positivity [digammaHeatMass_nonneg t]) (by positivity)

lemma heatTest_ofReal (t x : ℝ) : heatTest (t : ℂ) x = (Real.exp (-t * x) : ℂ) := by
  have he : -(t : ℂ) * (x : ℂ) = ((-t * x : ℝ) : ℂ) := by push_cast; rfl
  unfold heatTest
  rw [he, ← Complex.ofReal_exp]

theorem actual_negative_pair_heat_area
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (t : ℝ) (ht : 0 < t) :
    (∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure) ≤
      heatVariationConstant t * (OrbitSurface.area Γ univ).toReal / 2 := by
  have hc : (C.count : ℝ) ≤ 3 * (CompleteFiniteType.negativeEuler Γ hf : ℝ) := by
    exact_mod_cast CuspAtlasCount.count_le_three_negativeEuler Γ C hf
  have hd := digammaHeatMass_nonneg t
  have hmul := mul_le_mul_of_nonneg_right
    (div_le_div_of_nonneg_right hc (show 0 ≤ 2 * Real.pi by positivity)) hd
  have harea : (OrbitSurface.area Γ univ).toReal =
      2 * Real.pi * (CompleteFiniteType.negativeEuler Γ hf : ℝ) := by
    rw [CompleteFiniteType.geometric_gauss_bonnet Γ hf,
      ENNReal.toReal_ofReal (by positivity)]
  calc
    _ ≤ (CompleteFiniteType.negativeEuler Γ hf : ℝ) / 2 +
        (C.count : ℝ) / (2 * Real.pi) * digammaHeatMass t + (C.count : ℝ) / 2 :=
      actual_counted_negative_pair_heat Γ C E hG hE hf t ht
    _ ≤ (CompleteFiniteType.negativeEuler Γ hf : ℝ) / 2 +
        (3 * (CompleteFiniteType.negativeEuler Γ hf : ℝ)) / (2 * Real.pi) *
          digammaHeatMass t + (3 * (CompleteFiniteType.negativeEuler Γ hf : ℝ)) / 2 := by
      linarith
    _ = _ := by
      rw [harea]
      unfold heatVariationConstant
      field_simp
      ring

theorem actual_real_heat_functional
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (t : ℝ) (ht : 0 < t) :
    ((∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂(actualNNRealPair Γ C E hG hE hf).1.toMeasure) -
      ∫ x : ℝ≥0, Real.exp (-t * (x : ℝ)) ∂(actualNNRealPair Γ C E hG hE hf).2.toMeasure) =
      (regularizedSpectralHeat Γ C E hG (t : ℂ)).re := by
  have h := congrArg Complex.re (actualNNReal_heat_functional Γ C E hG hE hf
    (t : ℂ) (by simpa only [Complex.ofReal_re] using ht))
  simp_rw [heatTest_ofReal] at h
  simpa only [integral_complex_ofReal, Complex.sub_re, Complex.ofReal_re] using h

/-- The actual signed C_c functional, uniformly over all tests dominated
by the heat weight. The chosen positive pair is used only to prove the
inequality; its sum is not asserted to be Jordan total variation. -/
theorem actual_weighted_compact_dual_bound
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤)
    (t : ℝ) (ht : 0 < t) (F : CompactlySupportedContinuousMap ℝ≥0 ℝ)
    (hF : ∀ x, |F x| ≤ Real.exp (-t * (x : ℝ))) :
    |WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0
      (actualNNRealSigned Γ C E hG hE hf) F| ≤
      (regularizedSpectralHeat Γ C E hG (t : ℂ)).re +
        heatVariationConstant t * (OrbitSurface.area Γ univ).toReal := by
  have hi := actualNNReal_heat_integrable Γ C E hG hE hf (t : ℂ)
    (by simpa only [Complex.ofReal_re] using ht)
  have hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ)))
      (actualNNRealPair Γ C E hG hE hf).1.toMeasure := by
    simpa only [real_heat_norm] using hi.1.norm
  have hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ)))
      (actualNNRealPair Γ C E hG hE hf).2.toMeasure := by
    simpa only [real_heat_norm] using hi.2.norm
  have hb := pair_weighted_dual_bound (actualNNRealPair Γ C E hG hE hf) F
    (fun x => Real.exp (-t * (x : ℝ))) hp hn hF
  rw [actual_real_heat_functional Γ C E hG hE hf t ht] at hb
  have hneg := actual_negative_pair_heat_area Γ C E hG hE hf t ht
  change |WP.Probability.radonDifferencePairing ℝ≥0 (actualNNRealPair Γ C E hG hE hf) F| ≤ _
  linarith

end WP.V5.Stage1.RegularizedHeat.ResidualVariation
