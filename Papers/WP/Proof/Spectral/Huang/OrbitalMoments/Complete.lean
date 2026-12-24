import Papers.WP.Proof.Spectral.Huang.OrbitalMoments.Interchange
import Papers.WP.Proof.Spectral.Funnel.ComplexLaplace.Representation

/-! Actual first-correction moments on the original vertical line, including
TRUE absolute Fubini and the same actual A(z). No desired Cauchy law field. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualOrbitalMoments
open WP WP.External WP.V5.Spectral CriticalMeanSource
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.NativeFullAssembly
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open MeasureTheory Set Complex ModelZeta ShiftedFourier PositiveOrbital ComplexLaplace IntegratedAnalytic
open scoped CompactlySupported

/-- ONE geometric measure precedes ALL original bumps/extensions/positive
powers/normalized zeta functions and vertical lines. Every moment is derived
from the actual fixed-n characterization and true Fourier--Laplace Fubini. -/
theorem exists_actual_positive_moments_vertical_A {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) :
    ∃ mu : Measure ℝ, mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      (∀ phi : C_c(ℝ, ℝ), (∫ u, phi u ∂mu) = orbitalPairing phi) ∧
      ∀ (b : HuangBump) (E : ActualWeightedExtension G H A b) (j : ℕ), 1 ≤ j →
        Integrable (huangConvolutionTest b j) mu ∧
        ∀ (Z : Waist → ℂ → ℂ), ActualZetaContinuation Z → ∀ sigma : ℝ, 1 < sigma →
          Integrable (fourierLaplaceKernel b j sigma) (volume.prod mu) ∧
          Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
            actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ))) ∧
          ((E.functional 3 (fun x => x^(j-1))-2*E.functional 2 (fun x => x^(j-1))+
            E.functional 1 (fun x => x^(j-1)) : ℝ) : ℂ) =
              ((1/(2*Real.pi) : ℝ) : ℂ)*
                ∫ r : ℝ, sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
                  actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ)) := by
  obtain ⟨mu, hreg, hloc, hpair, hmom⟩ :=
    exists_one_actual_measure_all_positive_moments G H A Bsrc Wsrc Dsrc BG J PC
  refine ⟨mu, hreg, hloc, hpair, ?_⟩
  intro b E j hj
  have : IsLocallyFiniteMeasure mu := hloc
  obtain ⟨hi, he⟩ := hmom b E j hj
  refine ⟨hi, ?_⟩
  intro Z hZ sigma hsigma
  have hp := actual_fourier_laplace_integrable mu hpair b j hj sigma hsigma
  have hA (r : ℝ) : actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ)) =
      measureTransform mu ((sigma : ℂ)-Complex.I*(r : ℂ)) := by
    apply (actual_A_eq_measure_transform mu hpair Z hZ _ ?_).2
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] using hsigma
  have hprod := hp.integral_prod_left
  have hint : Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
      actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ))) := by
    apply hprod.congr
    filter_upwards [] with r
    change (∫ u, sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))^j *
      kernel ((sigma : ℂ)-Complex.I*(r : ℂ)) u ∂mu) = _
    rw [integral_const_mul, hA]
    rfl
  refine ⟨hp, hint, ?_⟩
  rw [he]
  have hf := represented_measure_positive_moment_fourier mu hpair b j hj sigma hsigma
  simpa only [hA] using hf

end WP.V5.Spectral.ActualOrbitalMoments
