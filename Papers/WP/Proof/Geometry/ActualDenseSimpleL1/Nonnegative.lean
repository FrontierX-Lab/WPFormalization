import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Bounded

/-! Nonnegative Jacobian-integrable weights need not be bounded at zero.
Amplitude truncation is removed by the same actual first-moment identity. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H)
  (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
theorem original_nonnegative_simple_dense_l1 (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) L)) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      simpleSum H X L f / (ns i : ℝ)) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => ∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |simpleSum H X L f / (ns i : ℝ) -
        ∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t|
        ∂wpProbability G (gs i) (ns i)) atTop (𝓝 0) := by
  let fm (m : ℕ) (t : ℝ) := min (f t) (m : ℝ)
  have hfm (m : ℕ) : Measurable (fm m) := hf.min measurable_const
  have hfm0 (m : ℕ) (t : ℝ) : 0 ≤ fm m t := le_min (hf0 _) (Nat.cast_nonneg _)
  have hfmb (m : ℕ) : ∀ t ∈ Icc (0 : ℝ) L, |fm m t| ≤ (m : ℝ) := by
    intro t _
    rw [abs_of_nonneg (hfm0 m t)]
    exact min_le_right _ _
  have hJm (m : ℕ) := bounded_weight_jacobian_integrable L hL (fm m) (hfm m) _ (hfmb m)
  have hn := cusps_tendsto gs ns hg hd
  have hz := inverse_density_tendsto_zero gs ns hd
  have hInt := (theta_zero_nonnegative_simple_eventually_integrable H T MI gs ns
    (hg.eventually_ge_atTop 2) hn hz L hL f hf hf0 hJac).mono
      (fun i hi => hi.div_const (ns i : ℝ))
  have hMean := theta_zero_nonnegative_simple_real_mean H T MI gs ns
    (hg.eventually_ge_atTop 2) hn hz L hL f hf hf0 hJac
  have hCritInt := critical_jacobian_test_integrable P G L f hJac
  have hCrit : Tendsto (fun m => ∫t in Icc (0 : ℝ) L,
      fm m t*t*criticalPlanarDensity P G t) atTop
      (𝓝 (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)) := by
    apply tendsto_integral_of_dominated_convergence
      (fun t => f t*t*criticalPlanarDensity P G t)
    · intro m
      exact (critical_jacobian_test_integrable P G L (fm m) (hJm m)).aestronglyMeasurable
    · exact hCritInt
    · intro m
      filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
      have hc := critical_planar_density_nonneg P G t ht.1
      rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (mul_nonneg (hfm0 _ _) ht.1) hc)]
      exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right (min_le_left _ _) ht.1) hc
    · exact Eventually.of_forall (fun t => by
        apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually_ge_atTop (f t)] with m hm
        simp only [fm,min_eq_left hm])
  refine ⟨hInt,?_⟩
  apply nonnegative_approximation_l1 (fun i => wpProbability G (gs i) (ns i))
    (fun i X => simpleSum H X L f / (ns i : ℝ))
    (fun m i X => simpleSum H X L (fm m) / (ns i : ℝ))
    (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)
    (fun m => ∫t in Icc (0 : ℝ) L, fm m t*t*criticalPlanarDensity P G t)
    (actual_wp_probability_eventually (G:=G) gs ns hg hn) hInt
    (by simpa only [integral_div] using hMean)
  · intro m
    exact (original_bounded_simple_dense_l1 H T MI A AC B gs ns hg hd L hL (fm m)
      (hfm m) (hfm0 m) _ (hfmb m)).1
  · intro m
    exact Eventually.of_forall (fun i X => div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun _ _ => min_le_left _ _)) (Nat.cast_nonneg _))
  · intro m
    simpa only [integral_div] using theta_zero_nonnegative_simple_real_mean H T MI gs ns
      (hg.eventually_ge_atTop 2) hn hz L hL (fm m) (hfm m) (hfm0 m) (hJm m)
  · intro m
    exact (original_bounded_simple_dense_l1 H T MI A AC B gs ns hg hd L hL (fm m)
      (hfm m) (hfm0 m) _ (hfmb m)).2
  · exact hCrit

end WP.V5.DenseSimple
