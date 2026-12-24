import Papers.WP.Proof.Spectral.Huang.OrbitalMoments.Polynomial
import Papers.WP.Proof.Spectral.Funnel.PositiveOrbitalMeasure.Measure

/-! ONE actual geometric orbital measure, BEFORE all bump choices and all
positive moments of ANY independently characterized actual extension. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualOrbitalMoments
open WP WP.External WP.V5.Spectral CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.NativeFullAssembly
open WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open MeasureTheory Set
open scoped CompactlySupported

theorem exists_one_actual_measure_all_positive_moments {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (Bsrc : WP.V5.Local.Joint.SourceBundle A.ambient A.complete_domain)
    (Wsrc : ClassicalWPSource Bsrc) (Dsrc : ClassicalBorderedWPSource Wsrc A.bordered)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics) :
    ∃ mu : Measure ℝ, mu.Regular ∧ IsLocallyFiniteMeasure mu ∧
      (∀ phi : C_c(ℝ, ℝ), (∫ u, phi u ∂mu) = PositiveOrbital.orbitalPairing phi) ∧
      ∀ (b : HuangBump) (E : ActualWeightedExtension G H A b) (j : ℕ), 1 ≤ j →
        Integrable (huangConvolutionTest b j) mu ∧
        E.functional 3 (fun x => x^(j-1)) - 2 * E.functional 2 (fun x => x^(j-1)) +
          E.functional 1 (fun x => x^(j-1)) = ∫ u, huangConvolutionTest b j u ∂mu := by
  obtain ⟨mu, hreg, hloc, hpair, hkappa⟩ :=
    PositiveOrbital.exists_actual_orbital_measure_and_kappa G H A Bsrc Wsrc Dsrc BG J PC
  refine ⟨mu, hreg, hloc, hpair, ?_⟩
  intro b E j hj
  obtain ⟨hc, hd⟩ := ShiftedFourier.actual_convolution_test_smooth_compact b j hj
  let phi : C_c(ℝ, ℝ) := ⟨⟨huangConvolutionTest b j, hd.continuous⟩, hc⟩
  obtain ⟨L, B, _hL, _hB, _ha, ht⟩ := actual_bump_tests b
  have : IsLocallyFiniteMeasure mu := hloc
  refine ⟨hd.continuous.integrable_of_hasCompactSupport hc, ?_⟩
  rw [actual_extension_positive_moment G H A b E j hj]
  exact hkappa phi ((j : ℝ)*L) B (ht j hj)

end WP.V5.Spectral.ActualOrbitalMoments
