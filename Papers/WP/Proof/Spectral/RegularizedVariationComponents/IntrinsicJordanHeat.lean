import Papers.WP.Proof.Spectral.RegularizedVariationComponents.ActualV12

/-! The original complex heat functional is intrinsic to its local signed
Radon source. The unique local Jordan pair, not just the original arbitrary
difference pair, therefore satisfies the same full oriented heat identity. -/
noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane NNReal BigOperators
namespace WP.V5.Stage1.RegularizedHeat.WeightedJordan
open WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open SourceProposal ActualSignedRadon SignedIntegrals ResidualVariation NegativeRepresentative
open ScatteringPhase WP.Geometry.ActualOrientedPrimitive WP.Task2.CoefficientsWindows

theorem radonPair_measure_sum_eq (p q : WP.Probability.RadonDifferencePair ℝ≥0)
    (heq : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p =
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 q) :
    p.1.toMeasure + q.2.toMeasure = q.1.toMeasure + p.2.toMeasure := by
  let _instLeftFinite := radon_sum_locally_finite p.1 q.2
  let _instRightFinite := radon_sum_locally_finite q.1 p.2
  apply Measure.ext_of_integral_eq_on_compactlySupported
  intro F
  have hInt (u : WP.Probability.LocallyFiniteRadonMeasure ℝ≥0) :
      Integrable (fun x => F x) u.toMeasure := by
    simpa only [CompactlySupportedContinuousMap.coe_toContinuousMap] using
      F.continuous.integrable_of_hasCompactSupport (μ := u.toMeasure) F.hasCompactSupport
  have h := congrArg (fun m : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0 =>
    WP.Probability.LocallyFiniteSignedRadonMeasure.pairing ℝ≥0 m F) heq
  change (∫ x, F x ∂p.1.toMeasure) - (∫ x, F x ∂p.2.toMeasure) =
    (∫ x, F x ∂q.1.toMeasure) - (∫ x, F x ∂q.2.toMeasure) at h
  rw [integral_add_measure (hInt _) (hInt _), integral_add_measure (hInt _) (hInt _)]
  linarith

theorem radonPair_complex_integral_same (p q : WP.Probability.RadonDifferencePair ℝ≥0)
    (heq : WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 p =
      WP.Probability.LocallyFiniteSignedRadonMeasure.ofDifference ℝ≥0 q)
    (F : ℝ≥0 → ℂ) (hp : Integrable F p.1.toMeasure) (hn : Integrable F p.2.toMeasure)
    (hqp : Integrable F q.1.toMeasure) (hqn : Integrable F q.2.toMeasure) :
    (∫ x, F x ∂p.1.toMeasure) - (∫ x, F x ∂p.2.toMeasure) =
      (∫ x, F x ∂q.1.toMeasure) - (∫ x, F x ∂q.2.toMeasure) := by
  have h := congrArg (fun μ : Measure ℝ≥0 => ∫ x, F x ∂μ)
    (radonPair_measure_sum_eq p q heq)
  rw [integral_add_measure hp hqn, integral_add_measure hqp hn] at h
  linear_combination h

theorem uniform_actual_intrinsic_jordan_heat_v12 :
    ∃ c : ℝ → ℝ, (∀ t, 0 < c t) ∧
      ∀ (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
        (C : Cusps.CuspAtlas Γ) (E : Fin C.count → ℂ → ActualPDE.Surface Γ → ℂ)
        (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
        (_hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ ≠ ⊤),
      ∃ (m : WP.Probability.LocallyFiniteSignedRadonMeasure ℝ≥0)
        (j : WP.Probability.RadonDifferencePair ℝ≥0),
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
          Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ)) j.1.toMeasure ∧
          Integrable (fun x : ℝ≥0 => heatTest z (x : ℝ)) j.2.toMeasure ∧
          Summable (fun q : WP.Geometry.ActualOrientedPrimitive.Primitive Γ × ℕ =>
            ‖orientedRepetition Γ (geodesicHeatKernel z) q.1 q.2‖) ∧
          ((∫ x : ℝ≥0, heatTest z (x : ℝ) ∂j.1.toMeasure) -
            (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂j.2.toMeasure) =
              regularizedSpectralHeat Γ C E hG z) ∧
          ((∫ x : ℝ≥0, heatTest z (x : ℝ) ∂j.1.toMeasure) -
            (∫ x : ℝ≥0, heatTest z (x : ℝ) ∂j.2.toMeasure) =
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
  obtain ⟨c, hc, h⟩ := uniform_actual_local_jordan_v12
  refine ⟨c, hc, ?_⟩
  intro Γ _ _ C E hG hE hf
  obtain ⟨m, p, j, hp, hj, hjs, hunique, hphase, hderiv, hcc, hcomplex, hbound⟩ :=
    h Γ C E hG hE hf
  refine ⟨m, j, hj, hjs, hunique, hphase, hderiv, hcc, ?_, hbound⟩
  intro z hz
  obtain ⟨hip, hin, hsum, hspec, hgeom⟩ := hcomplex z hz
  have hsame := hj.trans hp.symm
  have hdom := radonPair_jordan_minimal j p hjs hsame
  have hjp := hip.mono_measure hdom.1
  have hjn := hin.mono_measure hdom.2
  have he := radonPair_complex_integral_same j p hsame
    (fun x : ℝ≥0 => heatTest z (x : ℝ)) hjp hjn hip hin
  exact ⟨hjp, hjn, hsum, he.trans hspec, he.trans hgeom⟩

end WP.V5.Stage1.RegularizedHeat.WeightedJordan
