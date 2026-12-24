import Papers.WP.Proof.Spectral.ActualCuspDenseSphereFullHeat.SphereJacobianMean

/-! Signed unbounded waist tests. Positive and negative parts are genuinely
integrable before the signed mean is formed. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseSphere
open WP WP.External WP.Critical WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean WP.V5.AnnularMean WP.V5.Stage1.SphereMean
open WP.V5.Stage1.PositivePlanar.Weighted

lemma positive_part_jacobian_integrable (R : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun L => f L * L) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun L => max (f L) 0 * L) (Icc (0 : ℝ) R) := by
  apply Integrable.mono' hJac.norm
    ((hf.max measurable_const).mul measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with L hL
  calc
    ‖max (f L) 0 * L‖ = max (f L) 0 * L :=
      Real.norm_of_nonneg (mul_nonneg (le_max_right _ _) hL.1)
    _ ≤ |f L| * L := mul_le_mul_of_nonneg_right
      (max_le (le_abs_self _) (abs_nonneg _)) hL.1
    _ = ‖f L * L‖ := by rw [norm_mul, Real.norm_eq_abs, Real.norm_of_nonneg hL.1]

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

theorem sphere_signed_jacobian_mean_formula (n : ℕ) (hn : 3 ≤ n)
    (R : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun L => f L * L) (Icc (0 : ℝ) R)) :
    Integrable (fun X : G.Moduli 0 n (fun _ => 0) => simpleSum H X R f)
      (wpProbability G 0 n) ∧
    (∫ X : G.Moduli 0 n (fun _ => 0), simpleSum H X R f ∂wpProbability G 0 n) /
      (n : ℝ) = ∫ L in Icc (0 : ℝ) R, f L * L * sphereSimpleDensity G n L := by
  let fp : ℝ → ℝ := fun L => max (f L) 0
  let fm : ℝ → ℝ := fun L => max (-f L) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfm : Measurable fm := hf.neg.max measurable_const
  have hJp := positive_part_jacobian_integrable R f hf hJac
  have hJn : IntegrableOn (fun L => (-f L) * L) (Icc (0 : ℝ) R) := by
    apply hJac.neg.congr
    exact Eventually.of_forall (fun L => by dsimp only [Pi.neg_apply]; ring)
  have hJm := positive_part_jacobian_integrable R (fun L => -f L) hf.neg hJn
  obtain ⟨hp, hep⟩ := sphere_nonnegative_jacobian_mean_formula H T MI n hn R fp hfp
    (fun L => le_max_right _ _) hJp
  obtain ⟨hm, hem⟩ := sphere_nonnegative_jacobian_mean_formula H T MI n hn R fm hfm
    (fun L => le_max_right _ _) hJm
  have he : (fun X : G.Moduli 0 n (fun _ => 0) => simpleSum H X R f) =
      (fun X => simpleSum H X R fp - simpleSum H X R fm) := by
    funext X
    change (∑ gamma ∈ shortSimpleFamily H X R, f (H.length gamma)) =
      (∑ gamma ∈ shortSimpleFamily H X R, fp (H.length gamma)) -
        (∑ gamma ∈ shortSimpleFamily H X R, fm (H.length gamma))
    rw [← Finset.sum_sub_distrib]
    exact Finset.sum_congr rfl (fun _ _ => (positive_negative_identity _).symm)
  refine ⟨he ▸ hp.sub hm, ?_⟩
  rw [he, integral_sub hp hm, sub_div, hep, hem,
    ← integral_sub (sphere_density_jacobian_integrable P G n R fp hfp hJp)
      (sphere_density_jacobian_integrable P G n R fm hfm hJm)]
  apply integral_congr_ae
  filter_upwards with L
  rw [← sub_mul, ← sub_mul]
  exact congrArg (fun x => x * L * sphereSimpleDensity G n L) (positive_negative_identity _)

theorem sphere_signed_jacobian_mean (R : ℝ) (hR : 0 ≤ R)
    (f : ℝ → ℝ) (hf : Measurable f)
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
    exact (sphere_signed_jacobian_mean_formula H T MI n hn R f hf hJac).1
  · apply (sphere_density_jacobian_integral_limit P G R hR f hf hJac).congr'
    filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
    exact (sphere_signed_jacobian_mean_formula H T MI n hn R f hf hJac).2.symm

end WP.V5.Stage1.RegularizedHeat.CuspDenseSphere
