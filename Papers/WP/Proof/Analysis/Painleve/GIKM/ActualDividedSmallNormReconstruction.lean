import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualDividedDensitySolve
import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevFiveComponentSpectralQuotient

/-! The actual divided frame identifies the correction chosen by the original small-norm solve. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Matrix Set PainleveKapaevActual PainleveSpectralConeActual PainleveVerticalActual
open scoped NNReal

/-- The exact original divided Lax frame equals the small-norm solution on the physical domain. -/
theorem eq_actualDividedCorrection_smallNormReconstruction {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) {b : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound
      (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2)) i j) b)
    (hSmall : kapaevFiveComponentBound ρ * (2 * (b : ℝ)) < 1) :
    let x : ℂ := -6 * (a : ℂ) ^ 2
    let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x)
    ∀ u : KapaevFiveComponentMatrixDensity ρ,
      u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw) →
      ‖u‖ ≤ kapaevFiveComponentBound ρ * ‖w‖ / (1 - kapaevFiveComponentBound ρ * (2 * (b : ℝ))) →
      EqOn (actualKapaevDeformedCorrection a ρ x)
        (kapaevFiveComponentCorrectionMatrix a ρ (w + mulKapaevFiveComponentJump u w hw))
        (actualDividedOffSupport a ρ) := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x)
  let f := actualDividedFiveComponentMatrixDensity h hx hZero
  let v := kapaevFiveComponentMatrixBoundary h false f
  dsimp only
  intro u hu hnorm
  obtain ⟨g, -, hUnique⟩ := existsUnique_kapaevFiveComponentMatrixCorrection h w hw hSmall
  have hv := actualDividedFiveComponent_is_small_norm_solution h hx hZero hw hSmall
  have huv : u = v := (hUnique u ⟨hu, hnorm⟩).trans (hUnique v hv).symm
  have hf : f = w + mulKapaevFiveComponentJump v w hw :=
    actualDividedFiveComponent_densityEquation h hx hZero hw
  intro z hz
  rw [huv, ← hf]
  ext i j
  exact eq_actualDividedCorrection_identity_add_density h hx hZero i j hz

/-- The small-norm solution retains the literal entire frame and determinant on the reference ray. -/
theorem eventually_actualDividedSmallNorm_referenceRay {a ρ : ℝ}
    (h : KapaevMixedContourScale a ρ) (hx : (-6 * (a : ℂ) ^ 2) ∈ actualKapaevRegularSet 0)
    (hZero : actualCyclicStokesJump 0 (-6 * (a : ℂ) ^ 2) = 1) {b : ℝ≥0}
    (hw : ∀ i j, KapaevFiveComponentJumpBound
      (kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier (-6 * (a : ℂ) ^ 2)) i j) b)
    (hSmall : kapaevFiveComponentBound ρ * (2 * (b : ℝ)) < 1) :
    let x : ℂ := -6 * (a : ℂ) ^ 2
    let w := kapaevFiveComponentResidualDensity h (actualPhysicalSaddleMultiplier x)
    ∀ u : KapaevFiveComponentMatrixDensity ρ,
      u = kapaevFiveComponentMatrixBoundary h false (w + mulKapaevFiveComponentJump u w hw) →
      ‖u‖ ≤ kapaevFiveComponentBound ρ * ‖w‖ / (1 - kapaevFiveComponentBound ρ * (2 * (b : ℝ))) →
      ∀ᶠ r : ℝ in atTop,
        let z := spectralConeRay r (Real.pi / 5)
        let R := kapaevFiveComponentCorrectionMatrix a ρ (w + mulKapaevFiveComponentJump u w hw) z
        R * kapaevFiveComponentBareFrame a z =
          upperStokes (actualKapaevH 0 x - 4 * (a : ℂ) ^ 3) * actualEntireMatrix 0 x z ∧ R.det = 1 := by
  let x : ℂ := -6 * (a : ℂ) ^ 2
  dsimp only
  intro u hu hNorm
  have hF := eq_actualDividedCorrection_smallNormReconstruction h hx hZero hw hSmall u hu hNorm
  filter_upwards [eventually_actualDividedReferenceRay_off_support h,
    eventually_actualKapaevDeformedCorrection_referenceRay h x] with r hr hm
  rw [← hF hr]
  exact ⟨hm, actualKapaevDeformedCorrection_det h x (actualDividedOffSupport_off_spectral hr)⟩

end WP.Analysis.PainleveKapaevSaddleActual
