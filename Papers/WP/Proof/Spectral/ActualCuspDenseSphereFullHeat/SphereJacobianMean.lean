import Papers.WP.Proof.Spectral.ActualCuspDenseSphereFullHeat.SphereJacobianDensity
import Papers.WP.Proof.RandomGeometry.SphereAnnularFirstMean.Signed

/-! Genuine unbounded nonnegative waist means on the SAME original sphere.
The only test input is integrability after multiplying by physical length. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseSphere
open WP WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SphereMean WP.V5.Stage1.SimpleFirstMean

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)

lemma sphere_kernel_jacobian_integrable (n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun L => f L * L) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun L => f L * sphereSimpleKernel G n L * L) (Icc (0 : ℝ) R) := by
  have hs : Stable 0 n := by unfold Stable; omega
  have hv : cuspVolume G 0 n ≠ 0 := ne_of_gt
    (WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G 0 n hs (by omega))
  have hn0 : (n : ℝ) ≠ 0 := by exact_mod_cast (show n ≠ 0 by omega)
  have hi := sphere_density_jacobian_integrable P G n R f hf hJac
  apply (hi.const_mul (cuspVolume G 0 n * (n : ℝ))).congr
  filter_upwards with L
  unfold sphereSimpleDensity
  field_simp

include T MI in
/-- No bound on f near zero is assumed, and the actual MI producer is consumed. -/
theorem sphere_nonnegative_jacobian_mean_formula (n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ L, 0 ≤ f L)
    (hJac : IntegrableOn (fun L => f L * L) (Icc (0 : ℝ) R)) :
    Integrable (fun X : G.Moduli 0 n (fun _ => 0) => simpleSum H X R f)
      (wpProbability G 0 n) ∧
    (∫ X : G.Moduli 0 n (fun _ => 0), simpleSum H X R f ∂wpProbability G 0 n) /
      (n : ℝ) = ∫ L in Icc (0 : ℝ) R, f L * L * sphereSimpleDensity G n L := by
  have hs : Stable 0 n := by unfold Stable; omega
  obtain ⟨hi, he⟩ := original_simple_nonnegative_mean T MI hs R f hf hf0
    (sphere_kernel_jacobian_integrable (G := G) n hn R f hf hJac)
  refine ⟨hi, ?_⟩
  rw [he]
  calc
    _ = (cuspVolume G 0 n)⁻¹ / (n : ℝ) *
        (∫ L in Icc (0 : ℝ) R, f L * sphereSimpleKernel G n L * L) := by ring
    _ = ∫ L in Icc (0 : ℝ) R,
        ((cuspVolume G 0 n)⁻¹ / (n : ℝ)) * (f L * sphereSimpleKernel G n L * L) :=
      (integral_const_mul _ _).symm
    _ = _ := by
      apply integral_congr_ae
      filter_upwards with L
      unfold sphereSimpleDensity
      ring

include T MI in
/-- First mean plus actual L1, for integrable physical-Jacobian tests. -/
theorem sphere_nonnegative_jacobian_mean (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ L, 0 ≤ f L)
    (hJac : IntegrableOn (fun L => f L * L) (Icc (0 : ℝ) R)) :
    (∀ᶠ n : ℕ in atTop, Integrable
      (fun X : G.Moduli 0 n (fun _ => 0) => simpleSum H X R f) (wpProbability G 0 n)) ∧
    Tendsto (fun n : ℕ =>
      (∫ X : G.Moduli 0 n (fun _ => 0), simpleSum H X R f ∂wpProbability G 0 n) /
        (n : ℝ)) atTop
      (𝓝 (∫ L in Icc (0 : ℝ) R,
        f L * L * WP.V5.Stage1.RegularizedHeat.CuspDenseLimit.criticalPlanarDensity P G L)) := by
  refine ⟨?_, ?_⟩
  · filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    exact (sphere_nonnegative_jacobian_mean_formula H T MI n hn R f hf hf0 hJac).1
  · apply (sphere_density_jacobian_integral_limit P G R hR f hf hJac).congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    exact (sphere_nonnegative_jacobian_mean_formula H T MI n hn R f hf hf0 hJac).2.symm

end WP.V5.Stage1.RegularizedHeat.CuspDenseSphere
