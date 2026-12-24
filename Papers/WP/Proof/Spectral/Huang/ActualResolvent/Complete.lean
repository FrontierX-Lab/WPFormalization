import Papers.WP.Proof.Spectral.Huang.ActualResolvent.GeometricInterchange
import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Multiplier
import Papers.WP.Proof.Spectral.Huang.OrbitalMoments.Complete

/-! The original actual initial Cauchy contour. The actual distribution,
actual measure, every positive moment, vertical bound and absolute exchange
are all internally produced from the SAME normal source. No contour or eta
identity is among the assumptions. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ActualResolvent
open WP WP.External CriticalMeanSource CriticalMeanProof CriticalCountProof
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Task2.CriticalMoving MeasureTheory Set Filter Complex
open WP.V5.Task2.CriticalMoving.Next WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open WP.V5.Spectral.ModelZeta WP.V5.Spectral.ShiftedFourier WP.V5.Spectral.IntegratedAnalytic
open WP.V5.Spectral.ComplexLaplace WP.V5.Spectral.ActualOrbitalMoments
open scoped _root_.Topology Distributions CompactlySupported

/-- Exact source initial contour, with the complete weighted Laurent series
(including its 1/v term), all positive repetitions, the original orientation
normalization and no removed endpoint atoms. -/
theorem exists_actual_initial_cauchy_contour {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (b : HuangBump) (E : ActualWeightedExtension G H A b) :
    ∃ (T : ComplexDistribution) (C : ℂ → ℂ),
      (∀ phi : RealTest, T phi =
        ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ)) ∧
      Distribution.dsupport (fun phi : RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      CauchyRepresentation T C ∧
      DifferentiableOn ℂ C (Complex.ofReal '' Distribution.dsupport (fun phi : RealTest => T phi))ᶜ ∧
      ∀ (Z : Waist → ℂ → ℂ), ActualZetaContinuation Z → ∀ (sigma v : ℝ),
        1 < sigma → huangMultiplierA b < v → (sourceMultiplierF b (sigma : ℂ)).re < v →
        Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
          ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
            actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ))) ∧
        C (v : ℂ) = ((1/(2*Real.pi) : ℝ) : ℂ) *
          ∫ r : ℝ, sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
            ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
              actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ)) := by
  obtain ⟨mu, _hreg, hloc, hpair, hmom⟩ :=
    exists_actual_positive_moments_vertical_A G H A B W D BG J PC
  let : IsLocallyFiniteMeasure mu := hloc
  obtain ⟨T, hT, hs, hc⟩ :=
    ActualDistribution.actual_weighted_second_compact_distribution_exists G H A B W D b E
  obtain ⟨C, hC, han, _hjump, _hvan⟩ := compact_distribution_cauchy_jump T hc
  refine ⟨T, C, hT, hs, hC, han, ?_⟩
  intro Z hZ sigma v hsigma hva hvF
  let F : ℝ → ℂ := fun r => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))
  let AA : ℝ → ℂ := fun r => actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ))
  let M : ℝ := (sourceMultiplierF b (sigma : ℂ)).re
  let K : ℝ := (actualA Z (sigma : ℂ)).re
  obtain ⟨hM, _hFreal, hFint, hFb⟩ := actual_source_multiplier_vertical_bound b sigma
  have hz (r : ℝ) : 1 < ((sigma : ℂ)-Complex.I*(r : ℂ)).re := by
    simpa only [Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] using hsigma
  have hAb (r : ℝ) : ‖AA r‖ ≤ K := by
    have hh := actual_A_vertical_bound mu hpair Z hZ _ (hz r)
    simpa only [AA, K, Complex.sub_re, Complex.ofReal_re, Complex.mul_re, Complex.I_re,
      zero_mul, Complex.I_im, Complex.ofReal_im, mul_zero, sub_zero] using hh
  have hK : 0 ≤ K := (norm_nonneg (AA 0)).trans (hAb 0)
  have hAA : Continuous AA := by
    rw [continuous_iff_continuousAt]
    intro r
    have hline : Continuous (fun q : ℝ => (sigma : ℂ)-Complex.I*(q : ℂ)) := by fun_prop
    change ContinuousAt (actualA Z ∘ (fun q : ℝ => (sigma : ℂ)-Complex.I*(q : ℂ))) r
    exact ContinuousAt.comp (f := fun q : ℝ => (sigma : ℂ)-Complex.I*(q : ℂ))
      ((actual_A_analytic Z hZ _ (hz r)).continuousAt) hline.continuousAt
  obtain ⟨hint, hsum⟩ := geometric_integral_hasSum F AA M K v hM hK hvF hFint
    hAA.aestronglyMeasurable hFb hAb
  refine ⟨hint, ?_⟩
  have hlim := actual_cauchy_geometric_series G H A B W D b E T hT hc hs C hC v hva
  have hp (k : ℕ) :
      (((E.functional 3 (fun x : ℝ => x^k)-2*E.functional 2 (fun x : ℝ => x^k)+
          E.functional 1 (fun x : ℝ => x^k) : ℝ) : ℂ)/(v : ℂ)^(k+1)) =
      ((1/(2*Real.pi) : ℝ) : ℂ) * (∫ r : ℝ, F r^(k+1)*AA r/(v : ℂ)^(k+1)) := by
    have hh := (hmom b E (k+1) (by omega)).2 Z hZ sigma hsigma
    have he := hh.2.2
    simp only [Nat.add_sub_cancel] at he
    rw [he]
    simp only [div_eq_mul_inv]
    rw [integral_mul_const]
    dsimp [F, AA]
    ring
  simp_rw [hp] at hlim
  simp_rw [← Finset.mul_sum] at hlim
  exact tendsto_nhds_unique hlim (hsum.tendsto_sum_nat.const_mul ((1/(2*Real.pi) : ℝ) : ℂ))

end WP.V5.Spectral.ActualResolvent
