import Papers.WP.Proof.Spectral.ActualCuspDenseTorus.PositiveGenusPlanarIntegration
import Papers.WP.Proof.Spectral.ActualCuspDenseTorus.FixedPositiveGenusDensityLimit
import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.CriticalJacobianIntegral
import Papers.WP.Proof.Spectral.ActualCuspDenseWaist.RealJacobianPlanarMean

/-! Actual fixed-positive-genus WP means for every integrable length-Jacobian
weight. In particular the full repetition heat singularity is allowed. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist

lemma positive_genus_planar_density_nonneg (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g n : ℕ) (hg : 1 ≤ g)
    (hn : 1 ≤ n) (t : ℝ) (ht : 0 ≤ t) : 0 ≤ planarCutDensity P g n t := by
  have hvol : 0 < volumeModel P g n := by
    rw [← Geometry.cuspVolume_eq_volumeModel P G g n (by unfold Stable; omega)]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n
      (by unfold Stable; omega) hn
  unfold planarCutDensity
  apply Finset.sum_nonneg
  intro k _
  split_ifs with hk
  · exact mul_nonneg (mul_nonneg (div_nonneg (Nat.cast_nonneg _)
      (mul_nonneg hvol.le (Nat.cast_nonneg _)))
      (oneBoundaryEnd_nonneg P G g (n-k) (by unfold Stable; omega) t ht))
      (oneBoundaryEnd_nonneg P G 0 k (by unfold Stable; omega) t ht)
  · exact le_rfl

lemma density_jacobian_integrable (P : PsiTheory) (g n : ℕ) (R : ℝ)
    (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun t => f t * t * planarCutDensity P g n t / (n : ℝ))
      (Icc (0 : ℝ) R) := by
  obtain ⟨B, hB⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (full_planar_density_length_continuous P g n).continuousOn
  have hm : AEStronglyMeasurable (fun t => (f t * t) *
      (planarCutDensity P g n t / (n : ℝ))) (volume.restrict (Icc (0 : ℝ) R)) :=
    (hf.mul measurable_id).aestronglyMeasurable.mul
      (full_planar_density_length_continuous P g n).aestronglyMeasurable
  apply Integrable.mono' (hJac.norm.mul_const B) (by simpa only [mul_div_assoc] using hm)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  rw [mul_div_assoc, norm_mul]
  exact mul_le_mul_of_nonneg_left (hB t ht) (norm_nonneg _)

lemma fixed_positive_genus_jacobian_integral_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (g : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Tendsto (fun n : ℕ => ∫ t in Icc (0 : ℝ) R,
      f t * t * planarCutDensity P g n t / (n : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t)) := by
  have hu := fixed_positive_genus_full_density_uniform P G g hg R hR
  obtain ⟨B, hB, hb⟩ := critical_density_box_bound P G R
  have hb' := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show B < B + 1 by linarith) hb
  apply tendsto_integral_filter_of_dominated_convergence (fun t => ‖f t * t‖ * (B + 1))
  · exact Eventually.of_forall (fun n => by
      have hm : AEStronglyMeasurable (fun t => (f t * t) *
          (planarCutDensity P g n t / (n : ℝ))) (volume.restrict (Icc (0 : ℝ) R)) :=
        (hf.mul measurable_id).aestronglyMeasurable.mul
          (full_planar_density_length_continuous P g n).aestronglyMeasurable
      simpa only [mul_div_assoc] using hm)
  · filter_upwards [hb'] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    rw [mul_div_assoc, norm_mul]
    exact mul_le_mul_of_nonneg_left (hn t ht) (norm_nonneg _)
  · exact hJac.norm.mul_const _
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    simpa only [mul_div_assoc] using (hu.tendsto_at ht).const_mul (f t * t)

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

lemma positive_genus_normalized_nonnegative_planar_mean {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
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
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs (by omega)
  rw [positive_genus_planar_nn_density H T MI hg hn hv L₀ (fun t => ENNReal.ofReal (f t))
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

theorem fixed_positive_genus_planar_nn_mean (g : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Tendsto (fun n : ℕ => (ENNReal.ofReal (n : ℝ))⁻¹ *
      (∫⁻ X : G.Moduli g n (fun _ => 0), planarSum H X R (fun t => ENNReal.ofReal (f t))
        ∂wpProbability G g n)) atTop
      (𝓝 (ENNReal.ofReal (∫ t in Icc (0 : ℝ) R,
        f t * t * criticalPlanarDensity P G t))) := by
  have ht := ENNReal.continuous_ofReal.continuousAt.tendsto.comp
    (fixed_positive_genus_jacobian_integral_limit P G g hg R hR f hf hJac)
  apply ht.congr'
  filter_upwards [eventually_ge_atTop 2] with n hn
  exact (positive_genus_normalized_nonnegative_planar_mean H T MI hg hn R f hf hf0
    (fun t ht => positive_genus_planar_density_nonneg P G g n hg (by omega) t ht.1)
    (density_jacobian_integrable P g n R f hf hJac)).symm

theorem fixed_positive_genus_planar_real_mean (g : ℕ) (hg : 1 ≤ g)
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Tendsto (fun n : ℕ => (∫ X : G.Moduli g n (fun _ => 0), planarSum H X R f
      ∂wpProbability G g n) / (n : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t)) := by
  have ht := fixed_positive_genus_planar_nn_mean H T MI g hg R hR f hf hf0 hJac
  have hlim0 : 0 ≤ ∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t := by
    apply integral_nonneg_of_ae
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    exact mul_nonneg (mul_nonneg (hf0 t) ht.1) (critical_planar_density_nonneg P G t ht.1)
  have hr := (ENNReal.tendsto_toReal ENNReal.ofReal_ne_top).comp ht
  rw [ENNReal.toReal_ofReal hlim0] at hr
  apply hr.congr'
  exact Eventually.of_forall (fun n => by
    dsimp only [Function.comp_apply]
    rw [ENNReal.toReal_mul, ENNReal.toReal_inv, ENNReal.toReal_ofReal (Nat.cast_nonneg _),
      ←original_planar_nonnegative_integral_toReal H T MI hg R f hf hf0]
    ring)

theorem positive_genus_planar_jacobian_integrable {g n : ℕ} (hg : 1 ≤ g) (hn : 2 ≤ n)
    (R : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    Integrable (fun X : G.Moduli g n (fun _ => 0) => planarSum H X R f)
      (wpProbability G g n) := by
  have hEq := positive_genus_normalized_nonnegative_planar_mean H T MI hg hn R f hf hf0
    (fun t ht => positive_genus_planar_density_nonneg P G g n hg (by omega) t ht.1)
    (density_jacobian_integrable P g n R f hf hJac)
  have hNN : (∫⁻ X : G.Moduli g n (fun _ => 0), planarSum H X R
      (fun t => ENNReal.ofReal (f t)) ∂wpProbability G g n) ≠ ⊤ := by
    intro htop
    rw [htop, ENNReal.mul_top (ENNReal.inv_ne_zero.mpr ENNReal.ofReal_ne_top)] at hEq
    exact ENNReal.ofReal_ne_top hEq.symm
  have hm : AEMeasurable (fun X : G.Moduli g n (fun _ => 0) =>
      planarSum H X R (fun t => ENNReal.ofReal (f t))) (wpProbability G g n) :=
    (planarSum_measurable H T MI hg R (fun t => ENNReal.ofReal (f t))
      (by simpa only [Function.comp_def] using ENNReal.measurable_ofReal.comp hf)).aemeasurable
  apply (integrable_toReal_of_lintegral_ne_top hm hNN).congr
  exact Eventually.of_forall (fun X => by
    dsimp only
    unfold planarSum
    rw [ENNReal.toReal_sum (fun _ _ => ENNReal.ofReal_ne_top)]
    exact Finset.sum_congr rfl (fun _ _ => ENNReal.toReal_ofReal (hf0 _)))

end WP.V5.Stage1.RegularizedHeat.CuspDenseTorus
