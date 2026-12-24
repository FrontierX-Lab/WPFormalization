import Papers.WP.Proof.Spectral.RegularizedHeatSource.SelbergSeriesSummability
import Papers.WP.Proof.Spectral.ActualOrbitalAnalytic.ActualOrbitalHolomorphic

/-! Tonelli on the full oriented orbital heat. The integrable sum is
identified with the actual primitive Selberg repetition series. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0

namespace WP.V5.Stage1.RegularizedHeat

open Set MeasureTheory Real WP.Task2.CoefficientsWindows
open WP.Geometry.HyperbolicModel WP.Geometry.ActualOrientedPrimitive
open WP.V5.Stage1.OrbitalGaussian WP.V5.Stage1.RegularizedHeat.HeatAnalytic
open scoped _root_.Topology MatrixGroups UpperHalfPlane ENNReal

/-- Each literal orbital summand is nonnegative at positive real time. -/
theorem oriented_heat_repetition_real_nonnegative (Γ : Subgroup SL(2,ℝ))
    [IsCancelSMul Γ ℍ] (γ : Primitive Γ) (m : ℕ) (t : ℝ) (ht : 0<t) :
    0≤(orientedRepetition Γ (geodesicHeatKernel (t:ℂ)) γ m).re := by
  let ell := length Γ γ
  let u := ((m:ℝ)+1)*ell
  have hℓ : 0<ell := length_pos Γ γ
  have hu : 0<u := by dsimp [u]; positivity
  change 0≤(((ell:ℂ)/(2*(Real.sinh (u/2):ℂ)))*geodesicHeatKernel (t:ℂ) u).re
  rw [←Complex.ofReal_ofNat,←Complex.ofReal_mul,←Complex.ofReal_div,
    geodesic_heat_kernel_of_real ht,←Complex.ofReal_mul,Complex.ofReal_re]
  positivity [Real.sinh_pos_iff.mpr (half_pos hu)]

/-- The exact real Mellin transform on the original full finite-area
orbital series, summed over both orientations and every repetition. -/
theorem actual_full_orbital_heat_mellin (Γ : Subgroup SL(2,ℝ))
    [DiscreteTopology Γ] [IsCancelSMul Γ ℍ] (hf : OrbitSurface.area Γ univ≠⊤)
    (s : ℝ) (hs : 1<s) :
    IntegrableOn (fun t : ℝ => exp (-(s*(s-1))*t)*(actualHeatOrbitalTail Γ (fun _=>0) (t:ℂ)).re/t) (Ioi (0:ℝ)) ∧
      (∫ t in Ioi (0:ℝ), exp (-(s*(s-1))*t)*(actualHeatOrbitalTail Γ (fun _=>0) (t:ℂ)).re/t) =
        ∑' p : Primitive Γ × ℕ, orientedSelbergLogTerm Γ s p := by
  let Ω := Primitive Γ × ℕ
  let _ : Countable (Primitive Γ) := actual_oriented_primitive_countable Γ hf
  let I := Ioi (0:ℝ)
  let μ := (volume:Measure ℝ).restrict I
  let A (p : Ω) (t : ℝ) := (orientedRepetition Γ (geodesicHeatKernel (t:ℂ)) p.1 p.2).re
  let W (t : ℝ) := exp (-(s*(s-1))*t)
  let f (p : Ω) (t : ℝ) := W t*A p t/t
  let F (t : ℝ) := W t*(actualHeatOrbitalTail Γ (fun _=>0) (t:ℂ)).re/t
  let H := orientedSelbergLogTerm Γ s
  have hPos (p : Ω) (t : ℝ) (ht : t∈I) : 0≤f p t :=
    div_nonneg (mul_nonneg (Real.exp_pos _).le (oriented_heat_repetition_real_nonnegative Γ p.1 p.2 t ht)) ht.le
  have hI (p : Ω) : Integrable (f p) μ ∧ (∫ t, f p t ∂μ)=H p :=
    actual_oriented_repetition_mellin Γ p.1 p.2 s hs
  have hSumH : Summable H := actual_oriented_selberg_log_summable Γ hf s hs
  have hP (t : ℝ) (ht : t∈I) : Summable (fun p => f p t) ∧ F t=∑' p,f p t := by
    have htC : 0<(t:ℂ).re := by rw [Complex.ofReal_re]; exact ht
    obtain ⟨hS,hEq,_⟩ := full_oriented_heat Γ hf (t:ℂ) htC
    have hR := Complex.reCLM.summable hS.of_norm
    change Summable (fun p => A p t) at hR
    refine ⟨(hR.mul_left (W t)).div_const t,?_⟩
    unfold F
    rw [←hEq,Complex.re_tsum hS.of_norm]
    change W t*(∑' p,A p t)/t = _
    simp only [f,div_eq_mul_inv,←tsum_mul_left,←tsum_mul_right]
  have hAe : ∀ᵐ t ∂μ, t∈I := ae_restrict_mem measurableSet_Ioi
  have hF0 : 0≤ᵐ[μ] F := hAe.mono fun t ht => by
    rw [(hP t ht).2]
    exact tsum_nonneg (fun p=> hPos p t ht)
  have hFM : AEStronglyMeasurable F μ := by
    have hMap : MapsTo ((↑) : ℝ → ℂ) I {z : ℂ | 0<z.re} := by
      intro t ht
      change 0<t at ht
      simpa only [mem_ofPred_eq,Complex.ofReal_re] using ht
    have hC : ContinuousOn (fun t : ℝ => actualHeatOrbitalTail Γ (fun _=>0) (t:ℂ)) I :=
      (actual_full_orbital_heat_analyticOnNhd Γ hf).continuousOn.comp
        Complex.continuous_ofReal.continuousOn hMap
    have hWC : Continuous W := by dsimp [W]; fun_prop
    have hFC : ContinuousOn F I :=
      (hWC.continuousOn.mul (Complex.continuous_re.comp_continuousOn hC)).div
        continuous_id.continuousOn (fun t ht => (show 0<t from ht).ne')
    exact hFC.aestronglyMeasurable measurableSet_Ioi
  have hTonelli : (∫⁻ t, ENNReal.ofReal (F t) ∂μ) = ENNReal.ofReal (∑' p,H p) := by
    calc
      _ = ∫⁻ t, ∑' p, ENNReal.ofReal (f p t) ∂μ := by
        apply lintegral_congr_ae
        filter_upwards [hAe] with t ht
        rw [(hP t ht).2,ENNReal.ofReal_tsum_of_nonneg (fun p => hPos p t ht) (hP t ht).1]
      _ = ∑' p, ∫⁻ t, ENNReal.ofReal (f p t) ∂μ :=
        lintegral_tsum (fun p => (hI p).1.aestronglyMeasurable.aemeasurable.ennreal_ofReal)
      _ = ∑' p, ENNReal.ofReal (H p) := by
        congr 1
        funext p
        rw [←ofReal_integral_eq_lintegral_ofReal (hI p).1 (hAe.mono (hPos p)),(hI p).2]
      _ = _ := (ENNReal.ofReal_tsum_of_nonneg (orientedSelbergLogTerm_nonneg Γ s) hSumH).symm
  have hInt : Integrable F μ := ⟨hFM,(hasFiniteIntegral_iff_ofReal hF0).mpr (by rw [hTonelli]; exact ENNReal.ofReal_lt_top)⟩
  refine ⟨hInt,?_⟩
  change (∫ t, F t ∂μ)=_
  rw [integral_eq_lintegral_of_nonneg_ae hF0 hFM,hTonelli,
    ENNReal.toReal_ofReal (tsum_nonneg (orientedSelbergLogTerm_nonneg Γ s))]

end WP.V5.Stage1.RegularizedHeat
