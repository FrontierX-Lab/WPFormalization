import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.ActualJacobianPlanarMean

/-! The nonnegative actual ENNReal mean is the real Bochner mean of the
same finite physical catalog. No replacement random variable is used. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.CoefficientsVolume.PlanarCap

lemma critical_planar_density_nonneg (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (L : ℝ) (hL : 0 ≤ L) :
    0 ≤ criticalPlanarDensity P G L := by
  have hs := WP.V5.Stage1.OrbitalEndpoint.cap_real_hasSum_closed P G L xCritical hL
    ⟨Analysis.xCritical_pos_parameter.le, le_rfl⟩
  have hc : 0 ≤ (planarCapSeries P G L xCritical).re := by
    rw [← hs.tsum_eq]
    exact tsum_nonneg (fun j => mul_nonneg (cap_coefficient_nonneg P G L j)
      (pow_nonneg Analysis.xCritical_pos_parameter.le _))
  unfold criticalPlanarDensity
  exact div_nonneg (mul_nonneg (boundaryFactor_pos _ _).le hc)
    (mul_nonneg (by positivity) Analysis.xCritical_pos_parameter.le)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

lemma original_planar_nonnegative_integral_toReal {g n : ℕ} (hg : 1 ≤ g)
    (R : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t) :
    (∫ X : G.Moduli g n (fun _ => 0), planarSum H X R f ∂wpProbability G g n) =
      (∫⁻ X : G.Moduli g n (fun _ => 0), planarSum H X R
        (fun t => ENNReal.ofReal (f t)) ∂wpProbability G g n).toReal := by
  calc
    _ = ∫ X : G.Moduli g n (fun _ => 0), (planarSum H X R
        (fun t => ENNReal.ofReal (f t))).toReal ∂wpProbability G g n := by
      apply integral_congr_ae
      exact Eventually.of_forall (fun X => by
        dsimp only
        unfold planarSum
        rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
        exact (Finset.sum_congr rfl (fun _ _ => ENNReal.toReal_ofReal (hf0 _))).symm)
    _ = _ := by
      simpa only [Function.comp_def] using integral_toReal (μ := wpProbability G g n)
        (planarSum_measurable H T MI hg R (fun t => ENNReal.ofReal (f t))
          (by simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hf)).aemeasurable
        (Eventually.of_forall (fun X => lt_top_iff_ne_top.mpr
          (ENNReal.sum_ne_top.mpr (fun _ _ => ENNReal.ofReal_ne_top))))

theorem theta_zero_nonnegative_planar_real_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      planarSum H X R f ∂wpProbability G (gs j) (ns j)) / (ns j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t)) := by
  have ht := theta_zero_nonnegative_planar_jacobian_mean H T MI gs ns hgp hn hz R hR f hf hf0 hJac
  have hlim0 : 0 ≤ ∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (hf0 t) ht.1) (critical_planar_density_nonneg P G t ht.1)
  have hr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
  rw [ENNReal.toReal_ofReal hlim0] at hr
  apply hr.congr'
  filter_upwards [hgp] with j hj
  dsimp only [Function.comp_apply]
  rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Nat.cast_nonneg _),
    ← original_planar_nonnegative_integral_toReal H T MI (by omega) R f hf hf0]
  ring

theorem theta_zero_nonnegative_planar_eventually_integrable (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    ∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      planarSum H X R f) (wpProbability G (gs j) (ns j)) := by
  have ht := theta_zero_nonnegative_planar_jacobian_mean H T MI gs ns hgp hn hz R hR f hf hf0 hJac
  have he := ht.eventually (eventually_lt_nhds ENNReal.ofReal_lt_top)
  filter_upwards [hgp, he] with j hj hfin
  have hNN : (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      planarSum H X R (fun t => ENNReal.ofReal (f t)) ∂wpProbability G (gs j) (ns j)) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hfin
    exact (lt_irrefl _ hfin)
  have hm : AEMeasurable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      planarSum H X R (fun t => ENNReal.ofReal (f t))) (wpProbability G (gs j) (ns j)) :=
    (planarSum_measurable H T MI (g := gs j) (n := ns j) (by omega) R
    (fun t => ENNReal.ofReal (f t))
    (by simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hf)).aemeasurable
  apply (integrable_toReal_of_lintegral_ne_top hm hNN).congr
  exact Eventually.of_forall (fun X => by
    dsimp only
    unfold planarSum
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl (fun _ _ => ENNReal.toReal_ofReal (hf0 _)))

end WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
