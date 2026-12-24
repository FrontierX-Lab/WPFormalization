import Papers.WP.Proof.Spectral.RegularizedVariationComponents.LocalHeatParts
import Papers.WP.Proof.Spectral.CriticalScattering.Phase

/-! Actual local Hahn--Jordan realization and the original V.12 forms.
The original area/genus/cusp data and all four source terms remain literal;
the local Jordan pair is constructed, not supplied as a wanted field. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ActualSignedRadon SignedIntegrals ResidualVariation NegativeRepresentative
open ScatteringPhase WP.Geometry.ActualOrientedPrimitive WP.Task2.CoefficientsWindows

theorem actual_area_le_four_pi_topology
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (hf : OrbitSurface.area Γ univ ≠ ⊤) :
    (OrbitSurface.area Γ univ).toReal ≤ 4 * Real.pi *
      ((CompleteFiniteType.geometricGenus Γ hf : ℝ) + (CompleteFiniteType.cuspNumber Γ : ℝ)) := by
  have he : (CompleteFiniteType.negativeEuler Γ hf : ℝ) + 2 =
      2 * (CompleteFiniteType.geometricGenus Γ hf : ℝ) +
        (CompleteFiniteType.cuspNumber Γ : ℝ) := by
    exact_mod_cast CompleteFiniteType.negativeEuler_eq Γ hf
  have hne : (CompleteFiniteType.negativeEuler Γ hf : ℝ) =
      2 * (CompleteFiniteType.geometricGenus Γ hf : ℝ) +
        (CompleteFiniteType.cuspNumber Γ : ℝ) - 2 := by linarith
  rw [CompleteFiniteType.geometric_gauss_bonnet Γ hf,
    ENNReal.toReal_ofReal (by positivity), hne]
  nlinarith [Real.pi_pos, mul_nonneg Real.pi_pos.le
    (Nat.cast_nonneg (CompleteFiniteType.cuspNumber Γ) : (0 : ℝ) ≤ _)]

theorem uniform_actual_local_jordan_v12 :
    ∃ c : ℝ → ℝ, (∀ t, 0 < c t) ∧
      ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
        (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
        (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
        (_hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤),
      ∃ (m : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0)
        (p j : WP.Probability.RadonDifferencePair ℝ≥0),
        WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p = m ∧
        WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 j = m ∧
        j.1.toMeasure ⟂ₘ j.2.toMeasure ∧
        (∀ q : WP.Probability.RadonDifferencePair ℝ≥0,
          WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 q = m →
          q.1.toMeasure ⟂ₘ q.2.toMeasure → q = j) ∧
        (∀ r : ℝ, scatteringDeterminant Γ C E ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) =
          scatteringDeterminant Γ C E (1 / 2) * Complex.exp (Complex.I * (phase Γ C E r : ℂ))) ∧
        (∀ r : ℝ, deriv (phase Γ C E) r = logarithmicDensity Γ C E r) ∧
        (∀ F : CompactlySupportedContinuousMap ℝ≥0 ℝ,
          WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 m F =
          (∫ x : ℝ, F (Real.toNNReal x)
            ∂PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) -
          (1 / (4 * Real.pi)) * (∫ r : ℝ,
            (deriv (scatteringDeterminant Γ C E) ((1 / 2 : ℂ) + (r : ℂ) * Complex.I) /
              scatteringDeterminant Γ C E ((1 / 2 : ℂ) + (r : ℂ) * Complex.I)).re *
                F (Real.toNNReal (spectralEnergy r))) +
          (C.count : ℝ) / (2 * Real.pi) * (∫ r : ℝ,
            ((deriv Complex.Gamma (1 + (r : ℂ) * Complex.I) /
              Complex.Gamma (1 + (r : ℂ) * Complex.I)).re + Real.log 2) *
              F (Real.toNNReal (spectralEnergy r))) -
          ((C.count : ℝ) - (scatteringMatrix Γ C E (1 / 2)).trace.re) / 4 *
            F (1 / 4 : ℝ≥0)) ∧
        (∀ z : ℂ, 0 < z.re →
          Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ)) p.1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ)) p.2.toMeasure ∧
          Summable (fun q : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ =>
            ‖orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2‖) ∧
          ((∫ x : ℝ≥0, heatTest z (x : ℝ) ∂p.1.toMeasure) -
            (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂p.2.toMeasure) =
              regularizedSpectralHeat Γ C E hG z) ∧
          ((∫ x : ℝ≥0, heatTest z (x : ℝ) ∂p.1.toMeasure) -
            (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂p.2.toMeasure) =
              ((OrbitSurface.area Γ univ).toReal : ℂ) * hyperbolicPlaneHeatDensity z +
                ∑' q : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ,
                  orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2)) ∧
        (∀ t : ℝ, 0 < t →
          Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) j.1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) j.2.toMeasure ∧
          Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ)))
            (j.1.toMeasure + j.2.toMeasure) ∧
          (∫ x, Real.exp (-t * (x : ℝ)) ∂j.2.toMeasure) ≤ c t *
            ((CompleteFiniteType.geometricGenus Γ hf : ℝ) +
              (CompleteFiniteType.cuspNumber Γ : ℝ)) ∧
          (0 < CompleteFiniteType.cuspNumber Γ →
            (∫ x, Real.exp (-t * (x : ℝ)) ∂(j.1.toMeasure + j.2.toMeasure)) /
                (CompleteFiniteType.cuspNumber Γ : ℝ) ≤
              (regularizedSpectralHeat Γ C E hG (t : ℂ)).re /
                (CompleteFiniteType.cuspNumber Γ : ℝ) +
              c t * (1 + (CompleteFiniteType.geometricGenus Γ hf : ℝ) /
                (CompleteFiniteType.cuspNumber Γ : ℝ)))) := by
  refine ⟨fun t => 4 * Real.pi * heatVariationConstant t, ?_, ?_⟩
  · intro t
    exact mul_pos (by positivity) (heatVariationConstant_pos t)
  intro Γ _ _ C E hG hE hf
  let p := actualNNRealPair Γ C E hG hE hf
  have hi1 := actualNNReal_heat_integrable Γ C E hG hE hf (1 : ℂ) (by norm_num)
  have hreal : ∀ x : ℝ≥0, ‖heatTest (1 : ℂ) (x : ℝ)‖ =
      Real.exp (-1 * (x : ℝ)) := fun x => real_heat_norm 1 (x : ℝ)
  have hp1 : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.1.toMeasure := by
    simpa only [hreal] using hi1.1.norm
  have hn1 : Integrable (fun x : ℝ≥0 => Real.exp (-1 * (x : ℝ))) p.2.toMeasure := by
    simpa only [hreal] using hi1.2.norm
  let j := localJordanPair p hp1 hn1
  have hj : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 j =
      actualNNRealSigned Γ C E hG hE hf := localJordanPair_represents p hp1 hn1
  have hsing := localJordanPair_mutuallySingular p hp1 hn1
  refine ⟨actualNNRealSigned Γ C E hG hE hf, p, j, rfl, hj, hsing, ?_,
    determinant_eq_phase Γ C E hE hf, phase_deriv Γ C E hE hf, ?_, ?_, ?_⟩
  · intro q hqm hqs
    exact radonPair_jordan_unique q j hqs hsing (hqm.trans hj.symm)
  · intro F
    exact actualNNReal_compact_source_formula Γ C E hG hE hf F
  · intro z hz
    have h := actualNNReal_heat_oriented_identity Γ C E hG hE hf z hz
    exact ⟨h.1, h.2.1, h.2.2.1, actualNNReal_heat_functional Γ C E hG hE hf z hz, h.2.2.2⟩
  · intro t ht
    have hi := actualNNReal_heat_integrable Γ C E hG hE hf (t : ℂ)
      (by simpa only [Complex.ofReal_re] using ht)
    have hp : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.1.toMeasure := by
      simpa only [real_heat_norm] using hi.1.norm
    have hn : Integrable (fun x : ℝ≥0 => Real.exp (-t * (x : ℝ))) p.2.toMeasure := by
      simpa only [real_heat_norm] using hi.2.norm
    have hq := localJordanPair_heat_integrable p hp1 hn1 t hp hn
    have hNA : (∫ x, Real.exp (-t * (x : ℝ)) ∂j.2.toMeasure) ≤
        heatVariationConstant t * (OrbitSurface.area Γ univ).toReal / 2 := by
      rw [localJordanPair_negative_heat p hp1 hn1 t hp hn]
      exact (weightedSigned_negative_real_le p t hp hn).trans
        (actual_negative_pair_heat_area Γ C E hG hE hf t ht)
    have hVA : (∫ x, Real.exp (-t * (x : ℝ)) ∂(j.1.toMeasure + j.2.toMeasure)) ≤
        (regularizedSpectralHeat Γ C E hG (t : ℂ)).re +
          heatVariationConstant t * (OrbitSurface.area Γ univ).toReal := by
      rw [localJordanPair_variation_heat p hp1 hn1 t hp hn]
      have hV := weightedSigned_totalVariation_real_le p t hp hn
      have hM := actual_real_heat_functional Γ C E hG hE hf t ht
      have hN := actual_negative_pair_heat_area Γ C E hG hE hf t ht
      change (∫ x, Real.exp (-t * (x : ℝ)) ∂p.1.toMeasure) -
        (∫ x, Real.exp (-t * (x : ℝ)) ∂p.2.toMeasure) = _ at hM
      change (∫ x, Real.exp (-t * (x : ℝ)) ∂p.2.toMeasure) ≤ _ at hN
      linarith
    have hA := actual_area_le_four_pi_topology Γ hf
    have hc := heatVariationConstant_pos t
    have hmul := mul_le_mul_of_nonneg_left hA hc.le
    have hposA : 0 ≤ heatVariationConstant t * (OrbitSurface.area Γ univ).toReal :=
      mul_nonneg hc.le ENNReal.toReal_nonneg
    refine ⟨hq.1, hq.2, hq.1.add_measure hq.2, ?_, ?_⟩
    · nlinarith
    · intro hnpos
      have hnreal : (0 : ℝ) < CompleteFiniteType.cuspNumber Γ := by exact_mod_cast hnpos
      have hVG : (∫ x, Real.exp (-t * (x : ℝ)) ∂(j.1.toMeasure + j.2.toMeasure)) ≤
          (regularizedSpectralHeat Γ C E hG (t : ℂ)).re +
            (4 * Real.pi * heatVariationConstant t) *
              ((CompleteFiniteType.geometricGenus Γ hf : ℝ) +
                (CompleteFiniteType.cuspNumber Γ : ℝ)) := by nlinarith
      calc
        _ ≤ ((regularizedSpectralHeat Γ C E hG (t : ℂ)).re +
            (4 * Real.pi * heatVariationConstant t) *
              ((CompleteFiniteType.geometricGenus Γ hf : ℝ) +
                (CompleteFiniteType.cuspNumber Γ : ℝ))) /
                  (CompleteFiniteType.cuspNumber Γ : ℝ) :=
          div_le_div_of_nonneg_right hVG hnreal.le
        _ = _ := by field_simp; ring

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
