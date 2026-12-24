import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.FiniteL1
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Critical
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.TailTransfer

/-! The full original simple statistic for bounded nonnegative length
weights. Type tails are removed using their true first moments. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar

lemma bounded_weight_jacobian_integrable (L : ℝ) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    IntegrableOn (fun t => f t*t) (Icc (0 : ℝ) L) := by
  apply Integrable.mono' (integrable_const (C*L))
    (hf.aestronglyMeasurable.mul measurable_id.aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change |f t*t| ≤ _
  rw [abs_mul,abs_of_nonneg ht.1]
  exact mul_le_mul (hbound t ht) ht.2 ht.1
    ((abs_nonneg _).trans (hbound 0 ⟨le_rfl,hL⟩))

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
theorem original_bounded_simple_dense_l1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      simpleSum H X L f / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |simpleSum H X L f / (ns i : ℝ) -
        ∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  have hn := cusps_tendsto gs ns hg hd
  have hz := inverse_density_tendsto_zero gs ns hd
  have hJac := bounded_weight_jacobian_integrable L hL f hf C hbound
  have hFullInt := theta_zero_nonnegative_simple_eventually_integrable H T MI gs ns
    (hg.eventually_ge_atTop 2) hn hz L hL f hf hf0 hJac
  have hFullMean := theta_zero_nonnegative_simple_real_mean H T MI gs ns
    (hg.eventually_ge_atTop 2) hn hz L hL f hf hf0 hJac
  have hInt : ∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      simpleSum H X L f / (ns i : ℝ)) (wpProbability G (gs i) (ns i)) :=
    hFullInt.mono (fun _ hi => hi.div_const _)
  refine ⟨hInt,?_⟩
  apply nonnegative_approximation_l1 (fun i => wpProbability G (gs i) (ns i))
    (fun i X => simpleSum H X L f / (ns i : ℝ))
    (fun K i X => finiteCapStatistic H K L f X / (ns i : ℝ))
    (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)
    (fun K => ∑k ∈ Finset.range K, capLimit P k L f)
    (actual_wp_probability_eventually (G:=G) gs ns hg hn) hInt
    (by simpa only [integral_div] using hFullMean)
  · intro K
    exact (actual_finite_cap_centered_l1 H T MI A AC B gs ns hg hd K L hL f hf hf0
      C hbound).1
  · intro K
    exact Eventually.of_forall (fun i X => div_le_div_of_nonneg_right
      (finiteCapStatistic_le_original_simple H K L f hf0 X) (Nat.cast_nonneg _))
  · intro K
    simpa only [capLimit,integral_div] using
      (actual_finite_cap_first_mean_dense H T MI gs ns hg hd K L hL f hf C hbound).2
  · intro K
    exact (actual_finite_cap_centered_l1 H T MI A AC B gs ns hg hd K L hL f hf hf0
      C hbound).2
  · exact critical_cap_prefix_integral_limit P G L f hf hf0 hJac

end WP.V5.DenseSimple
