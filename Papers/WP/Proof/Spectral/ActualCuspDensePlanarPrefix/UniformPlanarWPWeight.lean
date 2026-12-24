import Papers.WP.Proof.Spectral.ActualCuspDensePlanarPrefix.UniformPlanarAllocationTail
import Papers.WP.Proof.Geometry.SimpleSmallWaist.PlanarWeights

/-! The new ALL-g>=2 / ALL-k physical density bound is consumed by the
ORIGINAL actual WP typeSum integration. Arbitrary nonnegative Borel
weights are admitted: no bounded-test or supplied expectation is needed. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators ENNReal
namespace WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
open WP WP.External WP.RandomGeometry WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.SmallWaist

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

theorem all_positive_genus_planar_weighted_nn_upper (L₀ : ℝ) (hL₀ : 0 ≤ L₀) :
    ∃ C : ℝ, 0 < C ∧ ∃ N : ℕ, 1 ≤ N ∧ ∀ g : ℕ, 2 ≤ g →
      ∀ n : ℕ, N ≤ n → ∀ L : ℝ, L ≤ L₀ → ∀ f : ℝ → ℝ≥0∞, Measurable f →
        (∫⁻ X : G.Moduli g n (fun _ => 0), planarSum H X L f ∂wpProbability G g n) ≤
          ENNReal.ofReal ((n : ℝ) * C) * (∫⁻ t in Icc (0 : ℝ) L, f t * ENNReal.ofReal t) := by
  obtain ⟨C, hC, N, hN, hb⟩ := all_positive_genus_planar_density_upper P G L₀ hL₀
  refine ⟨C, hC, N, hN, ?_⟩
  intro g hg n hn L hL f hf
  have hn1 : 1 ≤ n := hN.trans hn
  have hs : Stable g n := by unfold Stable; omega
  have hv : 0 < volumeModel P g n := by
    rw [← Geometry.cuspVolume_eq_volumeModel P G g n hs]
    exact WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs hn1
  have hnR : 0 < (n : ℝ) := by exact_mod_cast (show 0 < n by omega)
  rw [planar_weighted_nn_density H T MI hg hv L f hf]
  calc
    _ ≤ ∫⁻ t in Icc (0 : ℝ) L, f t * ENNReal.ofReal t * ENNReal.ofReal ((n : ℝ) * C) := by
      apply setLIntegral_mono' measurableSet_Icc
      intro t ht
      have hbt := (hb g hg n hn t ⟨ht.1, ht.2.trans hL⟩).2
      have hden : planarCutDensity P g n t ≤ (n : ℝ) * C := by
        simpa only [mul_comm] using (div_le_iff₀ hnR).mp hbt
      rw [ENNReal.ofReal_mul ht.1, mul_assoc]
      exact mul_le_mul' le_rfl (mul_le_mul' le_rfl (ENNReal.ofReal_le_ofReal hden))
    _ = _ := by
      simp_rw [mul_comm (_ * _) (ENNReal.ofReal ((n : ℝ) * C))]
      exact lintegral_const_mul' _ _ ENNReal.ofReal_ne_top

end WP.V5.Stage1.RegularizedHeat.CuspDensePrefix
