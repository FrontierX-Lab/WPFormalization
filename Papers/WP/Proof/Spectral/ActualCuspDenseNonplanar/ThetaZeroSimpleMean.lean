import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.CuspNonseparatingVanishing
import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.SeparatingWeightedExpectation
import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.AbsoluteHeatWaistMean
import Papers.WP.Proof.Geometry.SimpleSmallWaist.SimpleWeights

/-! The original full SIMPLE catalog is the exact planar/nonseparating/
two-positive-genus partition. Both nonplanar expectations divided by n
vanish; the all-k critical planar density supplies the actual theta=0 mean. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP WP.External WP.RandomGeometry
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include MI

theorem all_genus_cusp_normalized_separating_nn_vanishes (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (R : ℝ) (f : ℝ → ℝ≥0∞) (hf : Measurable f)
    (hJac : (∫⁻ t in Icc (0 : ℝ) R, f t * ENNReal.ofReal t) ≠ ⊤) :
    Tendsto (fun j => (ENNReal.ofReal (ns j : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0),
        WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R f ∂wpProbability G (gs j) (ns j)))
      atTop (𝓝 0) := by
  obtain ⟨C, _, N, _, hb⟩ := all_genus_separating_weighted_nn_upper T MI R
  let J := ∫⁻ t in Icc (0 : ℝ) R, f t * ENNReal.ofReal t
  have ht := ENNReal.Tendsto.mul_const (b := ENNReal.ofReal C * J)
    (ENNReal.tendsto_inv_nat_nhds_zero.comp hn)
    (Or.inr (ENNReal.mul_ne_top ENNReal.ofReal_ne_top hJac))
  simp only [zero_mul] at ht
  have ht' : Tendsto (fun j => (ENNReal.ofReal (ns j : ℝ))⁻¹ * (ENNReal.ofReal C * J))
      atTop (𝓝 0) := by
    simpa only [ENNReal.ofReal_natCast, Function.comp_apply] using ht
  have hzero : ∀ᶠ j in atTop, (0 : ℝ≥0∞) ≤ (ENNReal.ofReal (ns j : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0),
        WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R f ∂wpProbability G (gs j) (ns j)) :=
    Eventually.of_forall (fun _ => bot_le)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds ht' hzero
  filter_upwards [hgp, hn.eventually_ge_atTop N] with j hj hnj
  exact mul_le_mul' le_rfl (hb (gs j) hj (ns j) hnj R le_rfl f hf)

include H T MI in
theorem theta_zero_nonnegative_simple_nn_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Tendsto (fun j => (ENNReal.ofReal (ns j : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0), simpleSum H X R
        (fun t => ENNReal.ofReal (f t)) ∂wpProbability G (gs j) (ns j))) atTop
      (𝓝 (ENNReal.ofReal (∫ t in Icc (0 : ℝ) R,
        f t * t * criticalPlanarDensity P G t))) := by
  let F (t : ℝ) := ENNReal.ofReal (f t)
  have hF : Measurable F := ENNReal.measurable_ofReal.comp hf
  have hJ : (∫⁻ t in Icc (0 : ℝ) R, F t * ENNReal.ofReal t) ≠ ⊤ := by
    have hp : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) R)] (fun t => f t * t) := by
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      exact mul_nonneg (hf0 t) ht.1
    have h := (lintegral_ofReal_ne_top_iff_integrable hJac.aestronglyMeasurable hp).mpr hJac
    simpa only [F, ENNReal.ofReal_mul (hf0 _)] using h
  have hp := theta_zero_nonnegative_planar_jacobian_mean H T MI gs ns hgp hn hz R hR f hf hf0 hJac
  have hN := all_genus_cusp_normalized_nonseparating_nn_vanishes T MI gs ns hgp hn R F hF hJ
  have hS := all_genus_cusp_normalized_separating_nn_vanishes H T MI gs ns hgp hn R F hF hJ
  have ht := (hp.add hN).add hS
  simp only [add_zero] at ht
  apply ht.congr'
  filter_upwards [hgp] with j hj
  simp_rw [simpleSum_eq_three H T (by omega : 1 ≤ gs j)]
  have hmP := planarSum_measurable H T MI (g := gs j) (n := ns j) (by omega) R F hF
  have hmN := WP.V5.Stage1.NonseparatingMean.curveSum_measurable T MI
    (g := gs j) (n := ns j) R F hF
  have hsum := lintegral_add_left (μ := wpProbability G (gs j) (ns j)) (hmP.add hmN)
    (fun X => WP.V5.Stage1.PositiveSeparatingMean.curveSum T X R F)
  have hpn := lintegral_add_left (μ := wpProbability G (gs j) (ns j)) hmP
    (fun X => WP.V5.Stage1.NonseparatingMean.curveSum T X R F)
  simp only [Pi.add_apply] at hsum hpn
  dsimp only [F] at hsum hpn ⊢
  rw [hsum, hpn]
  ring

include H T MI in
theorem theta_zero_nonnegative_simple_real_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), simpleSum H X R f
      ∂wpProbability G (gs j) (ns j)) / (ns j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t)) := by
  have ht := theta_zero_nonnegative_simple_nn_mean H T MI gs ns hgp hn hz R hR f hf hf0 hJac
  have hlim : 0 ≤ ∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (hf0 t) ht.1) (critical_planar_density_nonneg P G t ht.1)
  have hr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
  rw [ENNReal.toReal_ofReal hlim] at hr
  apply hr.congr'
  filter_upwards [hgp] with j hj
  have hreal : (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), simpleSum H X R f
      ∂wpProbability G (gs j) (ns j)) =
      (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0), simpleSum H X R
        (fun t => ENNReal.ofReal (f t)) ∂wpProbability G (gs j) (ns j)).toReal := by
    have he := integral_toReal (μ := wpProbability G (gs j) (ns j))
      (simpleSum_nn_measurable H T MI (g := gs j) (n := ns j) (by omega) R
        (fun t => ENNReal.ofReal (f t))
        (by simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hf)).aemeasurable
      (Eventually.of_forall (fun X => lt_top_iff_ne_top.mpr (simpleSum_ofReal_ne_top H X R f)))
    rw [← he]
    apply integral_congr_ae
    exact Eventually.of_forall (fun X => (simpleSum_ofReal_toReal H X R f hf0).symm)
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Nat.cast_nonneg _), ← hreal]
  ring

include H T MI in
theorem theta_zero_absolute_simple_heat_real_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hzratio : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : 0 < z.re) :
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      simpleSum H X R (absoluteFullHeatWaist z) ∂wpProbability G (gs j) (ns j)) /
        (ns j : ℝ)) atTop (𝓝 (∫ L in Icc (0 : ℝ) R,
          absoluteFullHeatWaist z L * L * criticalPlanarDensity P G L)) :=
  theta_zero_nonnegative_simple_real_mean H T MI gs ns hgp hn hzratio R hR
    (absoluteFullHeatWaist z) (absolute_full_heat_waist_measurable z)
    (absolute_full_heat_waist_nonneg z) (absolute_full_heat_waist_jacobian_integrable z hz R)

include H T MI in
theorem theta_zero_nonnegative_simple_eventually_integrable (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    ∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G (gs j) (ns j)) := by
  have ht := theta_zero_nonnegative_simple_nn_mean H T MI gs ns hgp hn hz R hR f hf hf0 hJac
  have he := ht.eventually (eventually_lt_nhds ENNReal.ofReal_lt_top)
  filter_upwards [hgp, he] with j hj hfin
  have hNN : (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      simpleSum H X R (fun t => ENNReal.ofReal (f t)) ∂wpProbability G (gs j) (ns j)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hfin
    exact lt_irrefl _ hfin
  have hm : AEMeasurable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R (fun t => ENNReal.ofReal (f t))) (wpProbability G (gs j) (ns j)) :=
    (simpleSum_nn_measurable H T MI (g := gs j) (n := ns j) (by omega) R
      (fun t => ENNReal.ofReal (f t))
      (by simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hf)).aemeasurable
  apply (integrable_toReal_of_lintegral_ne_top hm hNN).congr
  exact Eventually.of_forall (fun X => simpleSum_ofReal_toReal H X R f hf0)

include H T MI in
theorem theta_zero_absolute_simple_heat_eventually_integrable (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hzratio : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (z : ℂ) (hz : 0 < z.re) :
    ∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R (absoluteFullHeatWaist z)) (wpProbability G (gs j) (ns j)) :=
  theta_zero_nonnegative_simple_eventually_integrable H T MI gs ns hgp hn hzratio R hR
    (absoluteFullHeatWaist z) (absolute_full_heat_waist_measurable z)
    (absolute_full_heat_waist_nonneg z) (absolute_full_heat_waist_jacobian_integrable z hz R)

end WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
