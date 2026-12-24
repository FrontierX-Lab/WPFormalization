import Papers.WP.Proof.Geometry.ActualFilledNormal.ClassCurveSpeed
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Exact changes of parameter for original global C¹ competitors of the
regularized length infimum. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
open Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups Topology ContDiff ENNReal Interval

namespace WP.V5.Spectral.ActualFilledNormal
open WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal

variable (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
local notation "A" => groupActualAtlas Γ
local notation "W" => groupActualWeight Γ

theorem group_curve_comp_parameter {γ : ℝ → FilledPoint Γ} {g : ℝ → ℝ}
    (hγ : IsC1Curve A γ) (hg : ContDiff ℝ 1 g) : IsC1Curve A (γ ∘ g) := by
  refine ⟨hγ.1.comp hg.continuous,?_⟩
  intro i
  exact (hγ.2 i).comp hg.contDiffOn (fun _ ht => ht)

theorem group_curveSpeed_comp_parameter {γ : ℝ → FilledPoint Γ} {g : ℝ → ℝ}
    (hγ : IsC1Curve A γ) (hg : ContDiff ℝ 1 g) (t : ℝ) :
    curveSpeed W (γ ∘ g) t = |deriv g t| * curveSpeed W γ (g t) := by
  let p := γ (g t)
  let H : ℝ → ℂ := (chartAt ℂ p) ∘ γ
  have hp : γ (g t) ∈ (chartAt ℂ p).source := mem_chart_source ℂ p
  have hRead := group_curve_speed_readout Γ γ hγ p (g t) hp
  have hRead' := group_curve_speed_readout Γ (γ ∘ g) (group_curve_comp_parameter Γ hγ hg) p t hp
  rw [hRead'.2,hRead.2]
  change Real.sqrt (groupPointCoefficient Γ p (H (g t))) * ‖fderiv ℝ (H ∘ g) t 1‖ =
    |deriv g t| * (Real.sqrt (groupPointCoefficient Γ p (H (g t))) * ‖fderiv ℝ H (g t) 1‖)
  have hD := ((hRead.1.differentiableAt (by norm_num)).hasFDerivAt).comp t
    ((hg.differentiable (by norm_num) t).hasFDerivAt)
  rw [hD.fderiv]
  change _ * ‖fderiv ℝ H (g t) (fderiv ℝ g t 1)‖ = _
  rw [fderiv_apply_one_eq_deriv,show deriv g t = deriv g t • (1 : ℝ) by simp,
    map_smul,norm_smul,Real.norm_eq_abs]
  simp only [smul_eq_mul,mul_one]
  ring

theorem group_curveSpeed_nonneg (γ : ℝ → FilledPoint Γ) (t : ℝ) :
    0 ≤ curveSpeed W γ t := by
  dsimp [curveSpeed,coordinateSpeed]
  positivity

theorem group_curveLength_eq_integral (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ) :
    curveLength W γ = ENNReal.ofReal (∫ t in (0 : ℝ)..1, curveSpeed W γ t) := by
  have hg := group_curveSpeed_continuous Γ γ hγ
  have hi : IntegrableOn (curveSpeed W γ) (Icc (0 : ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le zero_le_one).mp (hg.intervalIntegrable 0 1)
  unfold curveLength
  rw [intervalIntegral.integral_of_le zero_le_one,← integral_Icc_eq_integral_Ioc,
    ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ (group_curveSpeed_nonneg Γ γ))]

theorem group_integral_speed_comp_monotone {γ : ℝ → FilledPoint Γ} {g : ℝ → ℝ}
    (hγ : IsC1Curve A γ) (hg : ContDiff ℝ 1 g) (hmono : Monotone g) (a b : ℝ) :
    (∫ t in a..b, curveSpeed W (γ ∘ g) t) =
      ∫ t in g a..g b, curveSpeed W γ t := by
  simp_rw [group_curveSpeed_comp_parameter Γ hγ hg,abs_of_nonneg hmono.deriv_nonneg]
  simpa only [Function.comp_apply,mul_comm] using intervalIntegral.integral_comp_mul_deriv' (a := a) (b := b)
    (fun t _ => ((hg.differentiable (by norm_num)) t).hasDerivAt)
    hg.continuous_deriv_one.continuousOn
    (group_curveSpeed_continuous Γ γ hγ).continuousOn

theorem group_curveLength_reverse (γ : ℝ → FilledPoint Γ) (hγ : IsC1Curve A γ) :
    curveLength W (γ ∘ fun t : ℝ => 1-t) = curveLength W γ := by
  have hg : ContDiff ℝ 1 (fun t : ℝ => 1-t) := contDiff_const.sub contDiff_id
  rw [group_curveLength_eq_integral Γ _ (group_curve_comp_parameter Γ hγ hg),
    group_curveLength_eq_integral Γ _ hγ]
  congr 1
  have hd (t : ℝ) : deriv (fun s : ℝ => 1-s) t = -1 := ((hasDerivAt_id t).const_sub 1).deriv
  simp_rw [group_curveSpeed_comp_parameter Γ hγ hg,hd,abs_neg,abs_one,one_mul]
  simpa only [sub_self,sub_zero] using
    (intervalIntegral.integral_comp_sub_left (curveSpeed W γ) (a := (0 : ℝ)) (b := 1) 1)

end WP.V5.Spectral.ActualFilledNormal
