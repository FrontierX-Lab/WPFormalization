import Papers.WP.Proof.Geometry.ActualUniformInjectivity.PathComparison.ChartLength
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

noncomputable section
set_option autoImplicit false
namespace WP.V5.Spectral.UniformInjectivityPath
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel
open WP.V5.Local.ConformalWitness.CuspDiskFamily WP.V5.Local.ConformalWitness.FilledComplex
open WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Geometry.ConformalNormal Set Filter MeasureTheory
open scoped UpperHalfPlane MatrixGroups _root_.Topology ContDiff ENNReal

/-- A genuinely global smooth parametrization with constant endpoint
neighborhoods, not a piecewise-C1 competitor substituted into the infimum. -/
def flatSegment (z0 z1 : ℂ) (t : ℝ) : ℂ :=
  z0+Real.smoothTransition t • (z1-z0)

lemma flatSegment_c1 (z0 z1 : ℂ) : ContDiff ℝ 1 (flatSegment z0 z1) := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  exact contDiff_const.add (hc.smul contDiff_const)

lemma flatSegment_zero (z0 z1 : ℂ) : flatSegment z0 z1 0=z0 := by
  simp only [flatSegment,Real.smoothTransition.zero_of_nonpos (le_refl (0:ℝ)),zero_smul,add_zero]

lemma flatSegment_one (z0 z1 : ℂ) : flatSegment z0 z1 1=z1 := by
  simp only [flatSegment,Real.smoothTransition.one_of_one_le (le_refl (1:ℝ)),one_smul]
  abel

lemma flatSegment_stays (z0 z1 : ℂ) (t : ℝ) :
    ‖flatSegment z0 z1 t-z0‖ ≤ ‖z1-z0‖ := by
  have h0 := Real.smoothTransition.nonneg t
  have h1 := Real.smoothTransition.le_one t
  simp only [flatSegment,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg h0]
  exact mul_le_of_le_one_left (norm_nonneg _) h1

lemma flatSegment_speed (z0 z1 : ℂ) (t : ℝ) :
    ‖fderiv ℝ (flatSegment z0 z1) t 1‖ = deriv Real.smoothTransition t*‖z1-z0‖ := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hd : HasDerivAt (flatSegment z0 z1) (deriv Real.smoothTransition t • (z1-z0)) t :=
    ((hc.differentiable (by norm_num) t).hasDerivAt.smul_const (z1-z0)).const_add z0
  rw [fderiv_apply_one_eq_deriv,hd.deriv,norm_smul,Real.norm_eq_abs,
    abs_of_nonneg Real.smoothTransition.monotone.deriv_nonneg]

lemma transition_derivative_mass :
    (∫⁻t in Icc (0:ℝ) 1, ENNReal.ofReal (deriv Real.smoothTransition t))=1 := by
  have hc : ContDiff ℝ 1 Real.smoothTransition := Real.smoothTransition.contDiff
  have hint : IntervalIntegrable (deriv Real.smoothTransition) volume 0 1 :=
    hc.continuous_deriv_one.intervalIntegrable _ _
  have hi : IntegrableOn (deriv Real.smoothTransition) (Icc (0:ℝ) 1) volume :=
    (intervalIntegrable_iff_integrableOn_Icc_of_le (by norm_num)).mp hint
  have he := intervalIntegral.integral_deriv_eq_sub
    (fun t _ht => hc.differentiable (by norm_num) t) hint
  rw [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 by norm_num),
    ←integral_Icc_eq_integral_Ioc] at he
  have heq : (∫t in Icc (0:ℝ) 1, deriv Real.smoothTransition t)=1 := by
    simpa only [Real.smoothTransition.one_of_one_le (le_refl (1:ℝ)),
      Real.smoothTransition.zero_of_nonpos (le_refl (0:ℝ)),sub_zero] using he
  rw [←ofReal_integral_eq_lintegral_ofReal hi
    (Filter.Eventually.of_forall (fun t => Real.smoothTransition.monotone.deriv_nonneg)),heq]
  norm_num

theorem flatSegment_length (z0 z1 : ℂ) :
    (∫⁻t in Icc (0:ℝ) 1, ENNReal.ofReal ‖fderiv ℝ (flatSegment z0 z1) t 1‖) =
      ENNReal.ofReal ‖z1-z0‖ := by
  simp_rw [flatSegment_speed,ENNReal.ofReal_mul Real.smoothTransition.monotone.deriv_nonneg]
  rw [lintegral_mul_const' _ _ ENNReal.ofReal_ne_top,transition_derivative_mass,one_mul]

variable {Gamma : SurfaceGroup}{n : ℕ}(C : LabelledCuspGeometry Gamma n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

/-- Actual tensor control on a coordinate disk produces an actual upper
bound for the SAME original global-C1 path distance. -/
theorem intrinsicEDist_le_straight_chart (p : FilledPoint C.lift.group) (z0 z1 : ℂ) (R M : ℝ)
    (hD : ∀z : ℂ, ‖z-z0‖ ≤ R → z ∈ (chartAt ℂ p).target)
    (hM : ∀z : ℂ, ‖z-z0‖ ≤ R → pointCoefficient C p z ≤ M)
    (hz : ‖z1-z0‖ ≤ R) :
    intrinsicEDist (actualWeight C) ((chartAt ℂ p).symm z0) ((chartAt ℂ p).symm z1) ≤
      ENNReal.ofReal (Real.sqrt M*‖z1-z0‖) := by
  have hr (t : ℝ) : ‖flatSegment z0 z1 t-z0‖ ≤ R := (flatSegment_stays z0 z1 t).trans hz
  have h := intrinsicEDist_le_chart_upper C p (flatSegment z0 z1) (flatSegment_c1 z0 z1)
    (fun t => hD _ (hr t)) M (fun t _ht => hM _ (hr t))
  rw [flatSegment_zero,flatSegment_one,flatSegment_length,
    ←ENNReal.ofReal_mul (Real.sqrt_nonneg M)] at h
  exact h
end WP.V5.Spectral.UniformInjectivityPath
