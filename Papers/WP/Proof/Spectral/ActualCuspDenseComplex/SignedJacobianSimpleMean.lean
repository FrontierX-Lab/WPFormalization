import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.ThetaZeroSimpleMean

/-! Signed tests retain BOTH positive and negative actual catalog parts.
The length-Jacobian integrability condition is ordinary analysis, and no
signed mean, variance or paper endpoint is added as a hypothesis. -/
noncomputable section
set_option autoImplicit false
universe u v w a
open Set Filter MeasureTheory
open scoped Topology BigOperators
namespace WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
open WP WP.External WP.Task2.CoefficientsWindows
open WP.V5.Stage1.PositivePlanar.Weighted WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar

lemma positive_part_jacobian_integrable (R : ℝ) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    IntegrableOn (fun t => max (f t) 0 * t) (Icc (0 : ℝ) R) := by
  apply Integrable.mono' hJac.norm
    ((hf.max measurable_const).mul measurable_id).aestronglyMeasurable
  filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
  change ‖max (f t) 0 * t‖ ≤ ‖f t * t‖
  rw [Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonneg (mul_nonneg (le_max_right _ _) ht.1),
    abs_mul, abs_of_nonneg ht.1]
  exact mul_le_mul_of_nonneg_right (max_le (le_abs_self _) (abs_nonneg _)) ht.1

variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, a} G H) (MI : MirzakhaniIntegration G H T)
include T MI

theorem theta_zero_signed_simple_mean (gs ns : ℕ → ℕ)
    (hgp : ∀ᶠ j in atTop, 2 ≤ gs j) (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ) / (ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t * t) (Icc (0 : ℝ) R)) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0), simpleSum H X R f
      ∂wpProbability G (gs j) (ns j)) / (ns j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t)) := by
  let fp (t : ℝ) := max (f t) 0
  let fn (t : ℝ) := max (-f t) 0
  have hfp : Measurable fp := hf.max measurable_const
  have hfn : Measurable fn := hf.neg.max measurable_const
  have hfp0 : ∀ t, 0 ≤ fp t := fun _ => le_max_right _ _
  have hfn0 : ∀ t, 0 ≤ fn t := fun _ => le_max_right _ _
  have hpJ : IntegrableOn (fun t => fp t * t) (Icc (0 : ℝ) R) :=
    positive_part_jacobian_integrable R f hf hJac
  have hnJ : IntegrableOn (fun t => fn t * t) (Icc (0 : ℝ) R) := by
    apply positive_part_jacobian_integrable R (fun t => -f t) hf.neg
    apply hJac.neg.congr
    exact Eventually.of_forall (fun t => by dsimp only [Pi.neg_apply]; ring)
  have hp := theta_zero_nonnegative_simple_real_mean H T MI gs ns hgp hn hz R hR fp hfp hfp0 hpJ
  have hq := theta_zero_nonnegative_simple_real_mean H T MI gs ns hgp hn hz R hR fn hfn hfn0 hnJ
  have hpI := theta_zero_nonnegative_simple_eventually_integrable H T MI
    gs ns hgp hn hz R hR fp hfp hfp0 hpJ
  have hnI := theta_zero_nonnegative_simple_eventually_integrable H T MI
    gs ns hgp hn hz R hR fn hfn hfn0 hnJ
  have he {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
      simpleSum H X R f = simpleSum H X R fp - simpleSum H X R fn := by
    unfold simpleSum
    rw [← Finset.sum_sub_distrib]
    apply Finset.sum_congr rfl
    intro γ _
    exact (positive_negative_identity (f (H.length γ))).symm
  have hI : ∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G (gs j) (ns j)) := by
    filter_upwards [hpI, hnI] with j hpj hnj
    apply (hpj.sub hnj).congr
    exact Eventually.of_forall (fun X => (he X).symm)
  refine ⟨hI, ?_⟩
  have hpc := critical_jacobian_test_integrable P G R fp hpJ
  have hnc := critical_jacobian_test_integrable P G R fn hnJ
  have htarget : (∫ t in Icc (0 : ℝ) R, f t * t * criticalPlanarDensity P G t) =
      (∫ t in Icc (0 : ℝ) R, fp t * t * criticalPlanarDensity P G t) -
        (∫ t in Icc (0 : ℝ) R, fn t * t * criticalPlanarDensity P G t) := by
    rw [← integral_sub hpc hnc]
    apply integral_congr_ae
    exact Eventually.of_forall (fun t => by
      dsimp only
      rw [← sub_mul, ← sub_mul, show fp t - fn t = f t from positive_negative_identity _])
  rw [htarget]
  apply (hp.sub hq).congr'
  filter_upwards [hpI, hnI] with j hpj hnj
  simp_rw [he]
  rw [integral_sub hpj hnj]
  ring

end WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
