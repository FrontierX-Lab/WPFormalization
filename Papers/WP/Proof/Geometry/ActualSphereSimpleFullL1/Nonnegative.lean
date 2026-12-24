import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Source

/-! Removing the physical-weight amplitude cutoff on spheres, using the
SAME actual first mean and the proved bounded-weight centered L1. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
universe u v w z
namespace WP.V5.SphereSimpleFull
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean WP.V5.DenseSimple WP.V5.FixedSimple WP.V5.SphereSimple
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
theorem original_sphere_nonnegative_simple_l1 (L : ℝ) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t)
    (hJac : IntegrableOn (fun t => f t*t) (Icc (0 : ℝ) L)) :
    (∀ᶠ n in atTop, Integrable (fun X : G.Moduli 0 n (fun _ => 0) =>
      simpleSum H X L f/(n : ℝ)) (wpProbability G 0 n)) ∧
    Tendsto (fun n => ∫ X : G.Moduli 0 n (fun _ => 0),
      |simpleSum H X L f/(n : ℝ)-∫ t in Icc (0 : ℝ) L,
        f t*t*criticalPlanarDensity P G t| ∂wpProbability G 0 n) atTop (𝓝 0) := by
  let fm (m : ℕ) (t : ℝ) := min (f t) (m : ℝ)
  have hfm (m : ℕ) : Measurable (fm m) := hf.min measurable_const
  have hfm0 (m : ℕ) (t : ℝ) : 0 ≤ fm m t := le_min (hf0 _) (Nat.cast_nonneg _)
  have hfmb (m : ℕ) : ∀ t ∈ Icc (0 : ℝ) L, |fm m t| ≤ (m : ℝ) := by
    intro t _
    rw [abs_of_nonneg (hfm0 m t)]
    exact min_le_right _ _
  have hJm (m : ℕ) := bounded_weight_jacobian_integrable L hL (fm m) (hfm m) _ (hfmb m)
  have hz : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_zero,zero_div] using (tendsto_const_nhds (x:=(0 : ℝ)))
  have hMean := all_genus_simple_jacobian_mean H T MI (fun _ => 0) id tendsto_id hz
    L hL f hf hJac
  dsimp only [id] at hMean
  have hInt := hMean.1.mono (fun n hi => hi.div_const (n : ℝ))
  have hCritInt := critical_jacobian_test_integrable P G L f hJac
  have hCrit : Tendsto (fun m => ∫ t in Icc (0 : ℝ) L,
      fm m t*t*criticalPlanarDensity P G t) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)) := by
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
  apply nonnegative_approximation_l1 (fun n => wpProbability G 0 n)
    (fun n X => simpleSum H X L f/(n : ℝ))
    (fun m n X => simpleSum H X L (fm m)/(n : ℝ))
    (∫ t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)
    (fun m => ∫ t in Icc (0 : ℝ) L, fm m t*t*criticalPlanarDensity P G t)
    (by filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
        exact actual_wp_probability_large_cusp (G:=G) 0 n hn) hInt
    (by simpa only [integral_div] using hMean.2)
  · intro m
    exact (original_sphere_bounded_simple_l2_l1 H T MI A AC B L hL (fm m)
      (hfm m) (hfm0 m) _ (hfmb m)).1
  · intro m
    exact Eventually.of_forall (fun n X => div_le_div_of_nonneg_right
      (Finset.sum_le_sum (fun _ _ => min_le_left _ _)) (Nat.cast_nonneg _))
  · intro m
    have h := all_genus_simple_jacobian_mean H T MI (fun _ => 0) id tendsto_id hz
      L hL (fm m) (hfm m) (hJm m)
    dsimp only [id] at h
    simpa only [integral_div] using h.2
  · intro m
    exact (original_sphere_bounded_simple_l2_l1 H T MI A AC B L hL (fm m)
      (hfm m) (hfm0 m) _ (hfmb m)).2.2
  · exact hCrit

end WP.V5.SphereSimpleFull
