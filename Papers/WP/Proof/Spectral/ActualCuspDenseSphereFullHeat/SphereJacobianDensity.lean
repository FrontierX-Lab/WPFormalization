import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.DensityLimit
import Papers.WP.Proof.Spectral.ActualCuspDenseEndpoint.CriticalPlanarDensity

/-! The true sphere density limit against an integrable length-Jacobian weight.
The waist test itself need not be bounded near zero. -/
noncomputable section
set_option autoImplicit false
universe u v
open Set Filter MeasureTheory
open scoped Topology
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseSphere
open WP WP.External
open WP.V5.Stage1.SphereMean WP.V5.Stage1.RegularizedHeat.CuspDenseLimit

lemma sphere_critical_density_eq (P : PsiTheory) (G : WeilPeterssonGeometry.{u, v} P)
    (L : ℝ) : criticalSimpleDensity G L = criticalPlanarDensity P G L := by
  unfold criticalSimpleDensity criticalPlanarDensity
  ring

lemma sphere_density_jacobian_integrable (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (n : ℕ) (R : ℝ) (f : ℝ → ℝ)
    (hf : Measurable f) (hJac : IntegrableOn (fun L => f L * L) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun L => f L * L * sphereSimpleDensity G n L) (Icc (0 : ℝ) R) := by
  obtain ⟨C, hC⟩ := isCompact_Icc.exists_bound_of_continuousOn
    (sphereSimpleDensity_continuousOn G n R)
  have hm : AEStronglyMeasurable (fun L => f L * L * sphereSimpleDensity G n L)
      (volume.restrict (Icc (0 : ℝ) R)) :=
    (hf.mul measurable_id).aestronglyMeasurable.mul
      ((sphereSimpleDensity_continuousOn G n R).aestronglyMeasurable measurableSet_Icc)
  apply Integrable.mono' (hJac.norm.mul_const C) hm
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  rw [norm_mul]
  exact mul_le_mul_of_nonneg_left (hC L hL) (norm_nonneg _)

/-- A true DCT with ONE density envelope before all large n and all lengths. -/
theorem sphere_density_jacobian_integral_limit (P : PsiTheory)
    (G : WeilPeterssonGeometry.{u, v} P) (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun L => f L * L) (Icc (0 : ℝ) R)) :
    Tendsto (fun n : ℕ => ∫ L in Icc (0 : ℝ) R,
      f L * L * sphereSimpleDensity G n L) atTop
      (𝓝 (∫ L in Icc (0 : ℝ) R, f L * L * criticalPlanarDensity P G L)) := by
  obtain ⟨C, hC, N, hb⟩ := sphereSimpleDensity_uniform_box_bound G R hR
  have ht : Tendsto (fun n : ℕ => ∫ L in Icc (0 : ℝ) R,
      f L * L * sphereSimpleDensity G n L) atTop
      (𝓝 (∫ L in Icc (0 : ℝ) R, f L * L * criticalSimpleDensity G L)) := by
    apply tendsto_integral_filter_of_dominated_convergence (fun L => ‖f L * L‖ * C)
    · exact Eventually.of_forall (fun n =>
        (hf.mul measurable_id).aestronglyMeasurable.mul
          ((sphereSimpleDensity_continuousOn G n R).aestronglyMeasurable measurableSet_Icc))
    · filter_upwards [eventually_ge_atTop N] with n hn
      filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      rw [norm_mul, Real.norm_eq_abs (sphereSimpleDensity G n L)]
      exact mul_le_mul_of_nonneg_left (hb n hn L hL) (norm_nonneg _)
    · exact hJac.norm.mul_const C
    · filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
      exact (sphereSimpleDensity_tendsto G R hR L hL).const_mul (f L * L)
  simpa only [sphere_critical_density_eq] using ht

end WP.V5.Stage1.RegularizedHeat.CuspDenseSphere
