import Papers.WP.Proof.Spectral.Cheeger.ActualLipschitzSlopeEnergy
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeStability
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSlopeChain
import Papers.WP.Proof.Spectral.Cheeger.RelativeGeodesicSmoothLipschitz
import Papers.WP.Proof.Spectral.ActualGeneralCuspNorm.Source
import Papers.WP.Proof.Spectral.NormalWeakH1LinearOperations.Distribution

/-! The literal compact Lipschitz tests in the complete quotient's BV
relaxation admit original smooth approximants in value and slope. -/

noncomputable section
set_option autoImplicit false

namespace WP.Spectral.RelativeGeodesic

open Set Filter MeasureTheory WP.Analysis.MetricRelaxation
open WP.Geometry.HyperbolicModel WP.V5.Stage1.FermiCollar
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Task2.CriticalMoving WP.V5.DenseSpectral
open scoped ENNReal NNReal UpperHalfPlane MatrixGroups _root_.Topology

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
  (hf : OrbitSurface.area Γ univ ≠ ⊤)

local notation "ν" => OrbitSurface.area Γ

private def realComponent : ℂ →L[ℝ] ℂ := Complex.ofRealCLM.comp Complex.reCLM

private theorem actual_weakEnergy_real_component_le (u : OrbitSurface Γ → ℂ) :
    weakEnergy Γ (fun x => ((u x).re : ℂ)) ≤ weakEnergy Γ u := by
  refine le_iInf fun gx => le_iInf fun gy => le_iInf fun hw => ?_
  have hplane : planeLift Γ (realComponent ∘ u) = realComponent ∘ planeLift Γ u := by
    funext p
    by_cases hp : 0 < p.2 <;> simp [planeLift, ActualPDE.zeroExtendedLift, realComponent, hp]
  have hwR : IsWeakGradient Γ (realComponent ∘ u) (realComponent ∘ gx) (realComponent ∘ gy) := by
    change WeakGradientOn upperPlane (planeLift Γ (realComponent ∘ u)) _ _
    rw [hplane]
    exact WP.V5.Spectral.WeakLinear.weak_real_part (isOpen_lt continuous_const continuous_snd) hw
  have hEnergy : weakEnergy Γ (fun x => ((u x).re : ℂ)) =
      gradientEnergy Γ (realComponent ∘ gx) (realComponent ∘ gy) :=
    weakEnergy_eq_gradientEnergy Γ hwR
  rw [hEnergy]
  unfold gradientEnergy
  apply lintegral_mono
  intro p
  simp only [Function.comp_apply, realComponent, ContinuousLinearMap.comp_apply,
    Complex.ofRealCLM_apply, Complex.reCLM_apply, Complex.norm_real, Real.norm_eq_abs]
  gcongr <;> exact Complex.abs_re_le_norm _

include hf in
/-- Every real compact Lipschitz BV test has compact original smooth
approximants, with the L¹ value error and the squared slope error vanishing
against exactly the original quotient area. -/
theorem actual_lipschitz_compact_smooth_slope_approximation
    {f : OrbitSurface Γ → ℝ} {K : ℝ≥0} (hLip : LipschitzWith K f) (hcomp : HasCompactSupport f) :
    ∃ fs : ℕ → OrbitSurface Γ → ℝ,
      (∀ n, HasCompactSupport (fs n) ∧ (∃ L : ℝ≥0, LipschitzWith L (fs n)) ∧
        ContDiffOn ℝ (⊤ : ℕ∞) (ActualPDE.zeroExtendedLift Γ (fun x => (fs n x : ℂ)))
          ActualPDE.upperHalfPlaneSet) ∧
      Tendsto (fun n => ∫⁻ x, ‖f x - fs n x‖ₑ ∂ν) atTop (𝓝 0) ∧
      Tendsto (fun n => ∫⁻ x, localSlope (fs n - f) x ^ (2 : ℕ) ∂ν) atTop (𝓝 0) := by
  let : IsFiniteMeasure ν := ⟨lt_top_iff_ne_top.mpr hf⟩
  let U : OrbitSurface Γ → ℂ := fun x => (f x : ℂ)
  let hG := ActualOperator.closedDifferentialGraph_singleValued Γ
  have hU : MemLp U 2 ν := Complex.ofRealCLM.comp_memLp'
    (hLip.continuous.memLp_of_hasCompactSupport hcomp)
  have hE : ActualDualEnergy.energy Γ hG (hU.toLp U) < ⊤ := by
    rw [ApprovedClassical.actual_form_dictionary Γ hG U hU]
    exact actual_weakEnergy_lt_top_of_lipschitz Γ hf hLip
  obtain ⟨V, hV, hVcomp, _, hMass, hError, _⟩ :=
    WP.V5.Spectral.GeneralCuspNorm.actual_original_finite_energy_compact_approximation Γ hG
      (hU.toLp U) hE
  let fs (n : ℕ) (x : OrbitSurface Γ) := (V n x).re
  have hfsLip (n : ℕ) : ∃ L : ℝ≥0, LipschitzWith L (fs n) := by
    obtain ⟨L, hL⟩ := orbitSurface_lipschitz_of_contDiffOn_compactSupport Γ
      ((hV n).1.of_le (by simp)) (hVcomp n)
    refine ⟨L, LipschitzWith.of_dist_le_mul fun x y => ?_⟩
    apply le_trans _ (hL.dist_le_mul x y)
    rw [Real.dist_eq, dist_eq_norm, ← Complex.sub_re]
    exact Complex.abs_re_le_norm _
  have hRealLift (n : ℕ) : ActualPDE.zeroExtendedLift Γ (fun x => (fs n x : ℂ)) =
      realComponent ∘ ActualPDE.zeroExtendedLift Γ (V n) := by
    funext z
    by_cases hz : 0 < z.im <;> simp [ActualPDE.zeroExtendedLift, realComponent, fs, hz]
  refine ⟨fs, fun n => ⟨(hVcomp n).comp_left Complex.zero_re, hfsLip n, ?_⟩, ?_, ?_⟩
  · rw [hRealLift]
    exact realComponent.contDiff.comp_contDiffOn (hV n).1
  · have hL2 := (Lp.tendsto_Lp_iff_tendsto_eLpNorm'' V (fun n => (hV n).2) U hU).mp hMass
    have hSize : ν univ ^ (1 / 2 : ℝ) ≠ ⊤ :=
      ENNReal.rpow_ne_top_of_nonneg (by norm_num) (measure_ne_top ν univ)
    have hbound (n : ℕ) : (∫⁻ x, ‖f x - fs n x‖ₑ ∂ν) ≤
        eLpNorm (V n - U) 2 ν * ν univ ^ (1 / 2 : ℝ) := by
      have hM : AEStronglyMeasurable (V n - U) ν := ((hV n).2.sub hU).aestronglyMeasurable
      calc
        _ ≤ ∫⁻ x, ‖(V n - U) x‖ₑ ∂ν := by
          apply lintegral_mono
          intro x
          simp only [← ofReal_norm]
          apply ENNReal.ofReal_le_ofReal
          rw [Real.norm_eq_abs, abs_sub_comm]
          change |(V n x).re - (U x).re| ≤ ‖V n x - U x‖
          rw [← Complex.sub_re]
          exact Complex.abs_re_le_norm _
        _ = eLpNorm (V n - U) 1 ν := (eLpNorm_one_eq_lintegral_enorm hM).symm
        _ ≤ _ := by
          have hHalf : (1 : ℝ) / (1 : ℝ≥0∞).toReal - 1 / (2 : ℝ≥0∞).toReal = 1 / 2 := by norm_num
          simpa only [hHalf] using eLpNorm_le_eLpNorm_mul_rpow_measure_univ
            (p := 1) (q := 2) (by norm_num) hM
    have ht := ENNReal.Tendsto.mul_const hL2 (Or.inr hSize)
    exact tendsto_const_nhds.squeeze (by simpa only [zero_mul] using ht) (fun _ => bot_le) hbound
  · have hw (n : ℕ) : weakEnergy Γ (U - V n) =
        ActualDualEnergy.energy Γ hG (hU.toLp U - (hV n).2.toLp (V n)) := by
      rw [← MemLp.toLp_sub hU (hV n).2]
      exact (ApprovedClassical.actual_form_dictionary Γ hG _ (hU.sub (hV n).2)).symm
    have hWeak : Tendsto (fun n => weakEnergy Γ (U - V n)) atTop (𝓝 0) := by
      simpa only [hw] using hError
    apply tendsto_const_nhds.squeeze hWeak (fun _ => bot_le)
    intro n
    obtain ⟨L, hL⟩ := hfsLip n
    have hdiff : LipschitzWith (K + L) (f - fs n) := hLip.sub hL
    have heq : (fun x => ((f - fs n) x : ℂ)) = fun x => (((U - V n) x).re : ℂ) := by
      funext x
      simp [fs, U, Complex.sub_re]
    change (∫⁻ x, localSlope (fs n - f) x ^ (2 : ℕ) ∂ν) ≤ weakEnergy Γ (U - V n)
    rw [show fs n - f = -(f - fs n) by abel]
    have hNeg (x : OrbitSurface Γ) : localSlope (-(f - fs n)) x = localSlope (f - fs n) x :=
      localSlope_neg (f - fs n) x
    simp_rw [hNeg]
    rw [actual_lintegral_localSlope_sq_eq_weakEnergy Γ hf hdiff, heq]
    exact actual_weakEnergy_real_component_le Γ _

end WP.Spectral.RelativeGeodesic
