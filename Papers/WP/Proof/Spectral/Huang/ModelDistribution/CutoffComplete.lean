import Papers.WP.Proof.Spectral.Huang.ModelDistribution.SplitBeyond
import Papers.WP.Proof.Spectral.Huang.ModelDistribution.Multiplier
import Papers.WP.Proof.Spectral.Huang.FiniteCauchy.Complete

/-! The original actual Cauchy contour with a physically ENLARGED cutoff,
retaining both original tails and the same complete model integral. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
universe u v w
namespace WP.V5.Spectral.ModelDistribution
open MeasureTheory Set Complex Filter CriticalCountProof ShiftedFourier ActualResolvent ModelCauchy ModelZeta ZetaSplit FiniteCauchy
open WP.V5.Task2.CriticalMoving.Next
open WP WP.External CriticalMeanSource IntegratedAnalytic
open WP.V5.Local.Joint WP.V5.Local.WPSource WP.V5.Local.BorderedSource
open WP.V5.Spectral.NativeFullAssembly
open WP.External.PlanarJordanGeometry WP.External.PlanarRegionGeometry
open scoped _root_.Topology

/-- The actual NORMAL source supplies ALL inputs internally: its split,
its original-line H bound, and its actual finite deformation contour. -/
theorem exists_actual_holomorphic_contour_remainder_beyond {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
    (b : HuangBump) (q : ℝ) (hq : 1<q) (Smin : ℝ) :
    ∃ a sigma0 S R : ℝ, 1/2<a ∧ a<sigma0 ∧ sigma0<1 ∧ Smin ≤ S ∧ 0<S ∧ 0<R ∧
      AnalyticOnNhd ℂ (splitRemainder Z S) (rightHalfPlane a) ∧
      (∀ z : ℂ, 1<z.re → actualA Z z=modelIntegral S z+splitRemainder Z S z) ∧
      AnalyticOnNhd ℂ (contourRemainder b Z S a sigma0 R) {v : ℂ | q<‖v‖} ∧
      ∀ v : ℝ, (sourceMultiplierF b (2 : ℂ)).re<v →
        ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ, hContourKernel b Z S v (verticalCurve 2 r)) =
          contourRemainder b Z S a sigma0 R (v : ℂ) := by
  obtain ⟨sigma0,R,h0,h01,hR,hNew,hHorizontal,hOld⟩ :=
    source_deformation_contour_small b q 2 hq (by norm_num)
  obtain ⟨a,S,ha,ha0,_ha1,hSmin,hS,hH,hSplit⟩ :=
    source_actual_zeta_integral_split_beyond G H A B W D F Z hZ sigma0 h0 Smin
  obtain ⟨mu,hmu,_huniq⟩ := PositiveOrbital.exists_unique_actual_orbital_measure G H A B W D BG J PC
  let : IsLocallyFiniteMeasure mu := hmu.2.1
  have heq (z : ℂ) (hz : 1<z.re) := (hSplit z hz).2
  obtain ⟨K,hK0,hK⟩ := actual_original_h_vertical_bound mu hmu.2.2 Z hZ S 2 (by norm_num) heq
  refine ⟨a,sigma0,S,R,ha,ha0,h01,hSmin,hS,hR,hH,heq,?_,?_⟩
  · exact actual_contour_remainder_analytic b Z S a sigma0 R q K ha0 h01 hR hH hK hNew hHorizontal hOld
  · intro v hv
    exact actual_h_contour_remainder_equality b Z S a sigma0 R K v ha0 h0.le h01 hR hH hK0.le hK hv


/-- The original actual Cauchy difference equals a TRUE holomorphic
remainder near infinity. All distributions, split/contour parameters and
estimates are internally constructed from the same normal source. -/
theorem exists_actual_cauchy_model_difference_beyond {P : PsiTheory}
    (G : WeilPeterssonGeometry.{u,v} P) (H : HyperbolicCurveGeometry.{u,v,w} G)
    (A : HuangCarrierGeometry G H)
    (B : SourceBundle A.ambient A.complete_domain) (W : ClassicalWPSource B)
    (D : ClassicalBorderedWPSource W A.bordered)
    (F : SchulzeExact.NormalSourceFamily)
    (BG : ∀ s : Waist, CoreGeodesicBackground s)
    (J : PlanarJordanClassics) (PC : PlanarRegionClassics)
    (Z : Waist → ℂ → ℂ) (hZ : ActualZetaContinuation Z)
    (b : HuangBump) (E : ActualWeightedExtension G H A b) (q : ℝ) (hq : 1<q) (Smin : ℝ) :
    ∃ (T : WP.V5.Task2.CriticalMoving.ComplexDistribution) (C : ℂ → ℂ) (a sigma0 S R : ℝ),
      (∀ phi : WP.V5.Task2.CriticalMoving.RealTest, T phi =
        ((E.functional 3 phi-2*E.functional 2 phi+E.functional 1 phi : ℝ) : ℂ)) ∧
      Distribution.dsupport (fun phi : WP.V5.Task2.CriticalMoving.RealTest => T phi) ⊆ Icc 0 (huangMultiplierA b) ∧
      WP.V5.Task2.CriticalMoving.CauchyRepresentation T C ∧
      DifferentiableOn ℂ C
        (Complex.ofReal '' Distribution.dsupport (fun phi : WP.V5.Task2.CriticalMoving.RealTest => T phi))ᶜ ∧
      1/2<a ∧ a<sigma0 ∧ sigma0<1 ∧ Smin ≤ S ∧ 0<S ∧ 0<R ∧
      AnalyticOnNhd ℂ (contourRemainder b Z S a sigma0 R) {v : ℂ | q<‖v‖} ∧
      ∀ v : ℝ, (sourceMultiplierF b (2 : ℂ)).re<v →
        C (v : ℂ) - (∫ s : ℝ in Ioc 0 S, (FunnelLaplace.waistWeight s : ℂ) *
          (sourceMultiplierF b (modelExponent s : ℂ)/
            ((v : ℂ)-sourceMultiplierF b (modelExponent s : ℂ)))) =
          contourRemainder b Z S a sigma0 R (v : ℂ) := by
  obtain ⟨a,sigma0,S,R,ha,ha0,h01,hSmin,hS,hR,_hH,hSplit,hD,hEval⟩ :=
    exists_actual_holomorphic_contour_remainder_beyond G H A B W D F BG J PC Z hZ b q hq Smin
  obtain ⟨T,C,hT,hs,hC,han,hCv⟩ :=
    source_actual_cauchy_contour G H A B W D BG J PC b E
  refine ⟨T,C,a,sigma0,S,R,hT,hs,hC,han,ha,ha0,h01,hSmin,hS,hR,hD,?_⟩
  intro v hv
  obtain ⟨hAi,hAeq⟩ := hCv Z hZ 2 v (by norm_num) hv
  obtain ⟨hMi,_hRHS,hMeq⟩ := source_actual_model_cauchy b 2 v S (by norm_num) hS hv
  have hPoint (r : ℝ) : hContourKernel b Z S v (verticalCurve 2 r) =
      sourceMultiplierF b (verticalCurve 2 r)/((v : ℂ)-sourceMultiplierF b (verticalCurve 2 r))*
        actualA Z (verticalCurve 2 r) -
      sourceMultiplierF b (verticalCurve 2 r)/((v : ℂ)-sourceMultiplierF b (verticalCurve 2 r))*
        modelIntegral S (verticalCurve 2 r) := by
    have hz : 1<(verticalCurve 2 r).re := by simp [verticalCurve]
    rw [hSplit _ hz]
    unfold hContourKernel
    ring
  have hIntegral :
      ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ, hContourKernel b Z S v (verticalCurve 2 r)) =
      ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ,
        sourceMultiplierF b (verticalCurve 2 r)/((v : ℂ)-sourceMultiplierF b (verticalCurve 2 r))*
          actualA Z (verticalCurve 2 r)) -
      ((1/(2*Real.pi) : ℝ) : ℂ)*(∫ r : ℝ,
        sourceMultiplierF b (verticalCurve 2 r)/((v : ℂ)-sourceMultiplierF b (verticalCurve 2 r))*
          modelIntegral S (verticalCurve 2 r)) := by
    simp_rw [hPoint]
    dsimp only [verticalCurve]
    rw [integral_sub hAi hMi, mul_sub]
  rw [hAeq, ← hMeq]
  exact hIntegral.symm.trans (hEval v hv)

end WP.V5.Spectral.ModelDistribution
