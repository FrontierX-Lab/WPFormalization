import Papers.WP.Proof.Spectral.Huang.ActualResolvent.Complete

/-! Remove the internal closed-support radius condition using the original
nonnegative EVEN bump. The final domain is exactly real v>F(sigma). -/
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
open scoped _root_.Topology Distributions

lemma actual_source_multiplier_real_cosh (b : HuangBump) (sigma : ℝ) :
    (sourceMultiplierF b (sigma : ℂ)).re =
      ∫ u : ℝ, huangBumpConvolution b u*Real.cosh ((sigma-1/2)*u) := by
  let h : ℝ → ℝ := huangBumpConvolution b
  let t : ℝ := sigma-1/2
  have hi : Integrable (fun u : ℝ => h u*Real.exp (t*u)) :=
    ((bump_convolution_continuous b).mul (by fun_prop)).integrable_of_hasCompactSupport
      (bump_convolution_compact b).mul_right
  have him : Integrable (fun u : ℝ => h u*Real.exp (-(t*u))) :=
    ((bump_convolution_continuous b).mul (by fun_prop)).integrable_of_hasCompactSupport
      (bump_convolution_compact b).mul_right
  have hneg : (∫ u : ℝ, h u*Real.exp (-(t*u))) = ∫ u : ℝ, h u*Real.exp (t*u) := by
    calc
      _ = ∫ u : ℝ, h (-u)*Real.exp (t*(-u)) := by
        apply integral_congr_ae
        filter_upwards [] with u
        rw [show h (-u)=h u from (bump_convolution_even b) u]
        congr 1
        congr 1
        ring
      _ = _ := integral_neg_eq_self (fun u : ℝ => h u*Real.exp (t*u)) volume
  have hreal : (sourceMultiplierF b (sigma : ℂ)).re = ∫ u : ℝ, h u*Real.exp (t*u) := by
    have hh := congrArg Complex.re (source_multiplier_twist b sigma 0)
    simpa only [Complex.ofReal_zero, mul_zero, sub_zero, zero_mul,
      Complex.exp_zero, mul_one, integral_complex_ofReal, Complex.ofReal_re, h, t] using hh
  rw [hreal]
  have heq : (fun u : ℝ => h u*Real.cosh (t*u)) =
      (fun u : ℝ => (h u*Real.exp (t*u)+h u*Real.exp (-(t*u)))*(2:ℝ)⁻¹) := by
    funext u
    rw [Real.cosh_eq]
    ring
  change _ = ∫ u : ℝ, h u*Real.cosh (t*u)
  rw [heq, integral_mul_const, integral_add hi him, hneg]
  ring

lemma actual_source_multiplier_ge_a (b : HuangBump) (sigma : ℝ) (hsigma : 1 ≤ sigma) :
    huangMultiplierA b ≤ (sourceMultiplierF b (sigma : ℂ)).re := by
  rw [actual_source_multiplier_real_cosh]
  have hc := bump_convolution_continuous b
  have hcs := bump_convolution_compact b
  have hi : Integrable (fun u : ℝ => huangBumpConvolution b u*Real.cosh (u/2)) :=
    (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  have hi' : Integrable (fun u : ℝ => huangBumpConvolution b u*Real.cosh ((sigma-1/2)*u)) :=
    (hc.mul (by fun_prop)).integrable_of_hasCompactSupport hcs.mul_right
  apply integral_mono hi hi'
  intro u
  apply mul_le_mul_of_nonneg_left _ (bump_convolution_nonneg b u)
  apply Real.cosh_le_cosh.mpr
  rw [abs_div, abs_mul, abs_of_nonneg (by linarith : 0 ≤ sigma-1/2)]
  norm_num
  nlinarith [abs_nonneg u]

/-- EXACT paper initial Cauchy contour: sigma>1 and REAL v>F(sigma).
All actual distributions, absolute bounds and moment exchanges are OWN. -/
theorem source_actual_cauchy_contour {P : PsiTheory}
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
        1 < sigma → (sourceMultiplierF b (sigma : ℂ)).re < v →
        Integrable (fun r : ℝ => sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
          ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
            actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ))) ∧
        C (v : ℂ) = ((1/(2*Real.pi) : ℝ) : ℂ) *
          ∫ r : ℝ, sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ)) /
            ((v : ℂ)-sourceMultiplierF b ((sigma : ℂ)-Complex.I*(r : ℂ))) *
              actualA Z ((sigma : ℂ)-Complex.I*(r : ℂ)) := by
  obtain ⟨T, C, hT, hs, hC, han, hcont⟩ :=
    exists_actual_initial_cauchy_contour G H A B W D BG J PC b E
  refine ⟨T, C, hT, hs, hC, han, ?_⟩
  intro Z hZ sigma v hsigma hv
  exact hcont Z hZ sigma v hsigma ((actual_source_multiplier_ge_a b sigma hsigma.le).trans_lt hv) hv

end WP.V5.Spectral.ActualResolvent
