import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.RealJacobianPlanarMean
import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.CriticalJacobianIntegral
import Papers.WP.Proof.Spectral.ActualSimpleHeat.SimpleLimitHeatIntegrability

/-! The literal complex heat kernel and ALL n+1 positive repetitions are
used as an unbounded nonnegative physical test. Its length Jacobian is
proved integrable, then the actual theta=0 WP first-mean producer applies. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.OrbitalGaussian
open WP.V5.Stage1.RegularizedHeat.SimpleHeat
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

def absoluteFullHeatWaist (z : ℂ) (L : ℝ) : ℝ :=
  ∑' n : ℕ, ‖cutoffHeatRepetition L (fun _ => 0) z n‖

lemma absolute_full_heat_waist_nonneg (z : ℂ) (L : ℝ) :
    0 ≤ absoluteFullHeatWaist z L := tsum_nonneg (fun _ => norm_nonneg _)

lemma absolute_full_heat_waist_measurable (z : ℂ) : Measurable (absoluteFullHeatWaist z) := by
  unfold absoluteFullHeatWaist
  apply Measurable.tsum
  intro n
  unfold cutoffHeatRepetition geodesicHeatKernel
  fun_prop

theorem absolute_full_heat_waist_jacobian_integrable (z : ℂ) (hz : 0 < z.re) (R : ℝ) :
    IntegrableOn (fun L => absoluteFullHeatWaist z L * L) (Icc (0 : ℝ) R) := by
  obtain ⟨C, c, hC, hc, hb⟩ := geodesicHeatKernel_uniform_gaussian {z}
    isCompact_singleton (by intro w hw; simpa only [mem_singleton_iff.mp hw] using hz)
  let D := C * Real.sqrt (Real.pi / (c / 2))
  have hD : 0 ≤ D := by dsimp [D]; positivity
  apply Integrable.mono' (integrable_const D)
    ((absolute_full_heat_waist_measurable z).mul measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  change ‖absoluteFullHeatWaist z L * L‖ ≤ D
  rw [Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (absolute_full_heat_waist_nonneg z L) hL.1)]
  by_cases hzero : L = 0
  · simp only [hzero, mul_zero]
    exact hD
  · have hpos : 0 < L := lt_of_le_of_ne hL.1 (Ne.symm hzero)
    calc
      _ = L * absoluteFullHeatWaist z L := mul_comm _ _
      _ ≤ D * Real.exp (-(c / 2) * L ^ 2) :=
        full_waist_jacobian_gaussian L C c hpos hC hc z (hb z (mem_singleton z))
      _ ≤ D := mul_le_of_le_one_right hD
        (Real.exp_le_one_iff.mpr (mul_nonpos_of_nonpos_of_nonneg (by linarith) (sq_nonneg _)))

lemma absolute_heat_critical_integral_finite (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (z : ℂ) (hz : 0 < z.re) (R : ℝ) :
    IntegrableOn (fun L => absoluteFullHeatWaist z L * L * criticalPlanarDensity P G L)
      (Icc (0 : ℝ) R) :=
  critical_jacobian_test_integrable P G R (absoluteFullHeatWaist z)
    (absolute_full_heat_waist_jacobian_integrable z hz R)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

theorem theta_zero_absolute_planar_heat_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hzratio : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun j => (ENNReal.ofReal (ns j : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0),
        planarSum H X R (fun L => ENNReal.ofReal (absoluteFullHeatWaist z L))
          ∂wpProbability G (gs j) (ns j))) atTop
      (𝓝 (ENNReal.ofReal (∫ L in Icc (0 : ℝ) R,
        absoluteFullHeatWaist z L * L * criticalPlanarDensity P G L))) :=
  theta_zero_nonnegative_planar_jacobian_mean H T MI gs ns hgp hn hzratio R hR
    (absoluteFullHeatWaist z) (absolute_full_heat_waist_measurable z)
    (absolute_full_heat_waist_nonneg z) (absolute_full_heat_waist_jacobian_integrable z hz R)

theorem theta_zero_absolute_planar_heat_real_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hzratio : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      planarSum H X R (absoluteFullHeatWaist z) ∂wpProbability G (gs j) (ns j)) /
        (ns j : ℝ)) atTop (𝓝 (∫ L in Icc (0 : ℝ) R,
          absoluteFullHeatWaist z L * L * criticalPlanarDensity P G L)) :=
  theta_zero_nonnegative_planar_real_mean H T MI gs ns hgp hn hzratio R hR
    (absoluteFullHeatWaist z) (absolute_full_heat_waist_measurable z)
    (absolute_full_heat_waist_nonneg z) (absolute_full_heat_waist_jacobian_integrable z hz R)

theorem theta_zero_absolute_planar_heat_eventually_integrable (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hzratio : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : 0 < z.re) :
    ∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      planarSum H X R (absoluteFullHeatWaist z)) (wpProbability G (gs j) (ns j)) :=
  theta_zero_nonnegative_planar_eventually_integrable H T MI gs ns hgp hn hzratio R hR
    (absoluteFullHeatWaist z) (absolute_full_heat_waist_measurable z)
    (absolute_full_heat_waist_nonneg z) (absolute_full_heat_waist_jacobian_integrable z hz R)

end WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
