import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.JacobianPlanarDensity
import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.UniformPlanarWPWeight

/-! The integrable-Jacobian endpoint is consumed by the ORIGINAL actual
nonnegative WP catalog, with its real normalization by n. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

lemma normalized_nonnegative_planar_mean {g n : ℕ} (hg : 2 ≤ g) (hn : 1 ≤ n)
    (L₀ : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hden : ∀ t ∈ Icc (0 : ℝ) L₀, 0 ≤ planarCutDensity P g n t)
    (hInt : IntegrableOn (fun t => f t * t * planarCutDensity P g n t / (n : ℝ))
      (Icc (0 : ℝ) L₀)) :
    (ENNReal.ofReal (n : ℝ))⁻¹ * (∫⁻ X : G.Moduli g n (fun _ => 0),
      planarSum H X L₀ (fun t => ENNReal.ofReal (f t)) ∂wpProbability G g n) =
        ENNReal.ofReal (∫ t in Icc (0 : ℝ) L₀,
          f t * t * planarCutDensity P g n t / (n : ℝ)) := by
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  have hs : Stable g n := by unfold Stable; omega
  have hv : 0 < volumeModel P g n := by
    rw [← Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn
  rw [planar_weighted_nn_density H T MI hg hv L₀ (fun t => ENNReal.ofReal (f t))
    (by simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hf)]
  rw [← lintegral_const_mul' _ _ (ENNReal.inv_ne_top.mpr (ne_of_gt (ENNReal.ofReal_pos.mpr hnR)))]
  rw [ofReal_integral_eq_lintegral_ofReal hInt (by
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact div_nonneg (mul_nonneg (mul_nonneg (hf0 t) ht.1) (hden t ht)) hnR.le)]
  apply setLIntegral_congr_fun measurableSet_Icc
  intro t ht
  dsimp only
  rw [div_eq_mul_inv, ENNReal.ofReal_mul
    (mul_nonneg (mul_nonneg (hf0 t) ht.1) (hden t ht)),
    ENNReal.ofReal_inv_of_pos hnR]
  rw [show f t * t * planarCutDensity P g n t = f t * (t * planarCutDensity P g n t) by ring,
    ENNReal.ofReal_mul (hf0 t)]
  ring

theorem theta_zero_nonnegative_planar_jacobian_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (L₀ : ℝ) (hL₀ : 0 ≤ L₀) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) L₀)) :
    Tendsto (fun j => (ENNReal.ofReal (ns j : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli (gs j) (ns j) (fun _ => 0),
        planarSum H X L₀ (fun t => ENNReal.ofReal (f t)) ∂wpProbability G (gs j) (ns j)))
      atTop (𝓝 (ENNReal.ofReal (∫ t in Icc (0 : ℝ) L₀,
        f t * t * criticalPlanarDensity P G t))) := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (dense_weighted_jacobian_integral_limit P G gs ns hgp hn hz L₀ hL₀ f hf hJac)
  obtain ⟨C, hC, N, hN, hb⟩ := all_positive_genus_planar_density_upper P G L₀ hL₀
  apply ht.congr'
  filter_upwards [hgp, hn.eventually_ge_atTop N] with j hj hnj
  have hn1 : 1 ≤ ns j := hN.trans hnj
  have hnR : 0 < (ns j : ℝ) := by exact_mod_cast (show 0 < ns j by omega)
  have hInt : IntegrableOn (fun t => f t * t * planarCutDensity P (gs j) (ns j) t / (ns j : ℝ))
      (Icc (0 : ℝ) L₀) := by
    have hm : AEStronglyMeasurable (fun t => (f t * t) *
        (planarCutDensity P (gs j) (ns j) t / (ns j : ℝ)))
        (volume.restrict (Icc (0 : ℝ) L₀)) :=
      (hf.mul measurable_id).aestronglyMeasurable.mul
        (full_planar_density_length_continuous P (gs j) (ns j)).aestronglyMeasurable
    apply Integrable.mono' (hJac.norm.mul_const C) (by simpa only [mul_div_assoc] using hm)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [mul_div_assoc, norm_mul]
    simp only [Real.norm_eq_abs, abs_of_nonneg (hb (gs j) hj (ns j) hnj t ht).1]
    exact mul_le_mul_of_nonneg_left (hb (gs j) hj (ns j) hnj t ht).2 (abs_nonneg _)
  exact (normalized_nonnegative_planar_mean H T MI hj hn1 L₀ f hf hf0
    (fun t ht => by
      have h := (le_div_iff₀ hnR).mp (hb (gs j) hj (ns j) hnj t ht).1
      simpa only [zero_mul] using h) hInt).symm

end WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
