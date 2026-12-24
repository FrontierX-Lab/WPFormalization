import Papers.WP.Proof.Spectral.ActualCuspDenseSphereFullHeat.SphereSignedJacobianMean
import Papers.WP.Proof.Spectral.ActualCuspDenseTorusSimple.TorusComplexMean
import Papers.WP.Proof.Geometry.ActualCuspDominatedSimpleMean.Waist

/-! The original simple catalogue first mean, with the sphere and torus
handled by their actual one-edge integration formulae. -/
noncomputable section
set_option autoImplicit false
open Set Filter MeasureTheory
open scoped Topology
universe u v w z
namespace WP.V5.FixedSimple
open WP.External WP.RandomGeometry
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.SmallWaist
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.CuspDenseComplex
open WP.V5.Stage1.RegularizedHeat.CuspDenseSphere
open WP.V5.Stage1.RegularizedHeat.CuspDenseTorusSimple
open WP.V5.Stage1.PositivePlanar.Weighted
open WP.Task2.CoefficientsWindows
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include MI in
theorem all_genus_simple_jacobian_mean (gs ns : ℕ → ℕ)
    (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ)/(ns j : ℝ)) atTop (𝓝 0))
    (R : ℝ) (hR : 0 ≤ R) (f : ℝ → ℝ) (hf : Measurable f)
    (hJac : IntegrableOn (fun t => f t*t) (Icc (0 : ℝ) R)) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      simpleSum H X R f) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => (∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      simpleSum H X R f ∂wpProbability G (gs j) (ns j))/(ns j : ℝ)) atTop
      (𝓝 (∫ t in Icc (0 : ℝ) R, f t*t*criticalPlanarDensity P G t)) := by
  let hs (j : ℕ) := max 2 (gs j)
  have hnR : Tendsto (fun j => (ns j : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have htwo : Tendsto (fun j => (2 : ℝ)/(ns j : ℝ)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hnR
  have hratio : Tendsto (fun j => (hs j : ℝ)/(ns j : ℝ)) atTop (𝓝 0) := by
    apply squeeze_zero' (Eventually.of_forall (fun j =>
      div_nonneg (Nat.cast_nonneg _) (Nat.cast_nonneg _))) ?_ (by simpa using hz.add htwo)
    exact Eventually.of_forall (fun j => by
      have hN : max 2 (gs j) ≤ gs j + 2 := max_le (by omega) (by omega)
      have hReal : (hs j : ℝ) ≤ (gs j : ℝ)+2 := by exact_mod_cast hN
      simpa only [add_div] using div_le_div_of_nonneg_right hReal (Nat.cast_nonneg (ns j)))
  have hhigh := theta_zero_signed_simple_mean H T MI hs ns
    (Eventually.of_forall (fun j => le_max_left _ _)) hn hratio R hR f hf hJac
  have hzero := sphere_signed_jacobian_mean H T MI R hR f hf hJac
  have hone := torus_signed_simple_mean H T MI R hR f hf hJac
  refine ⟨?_,?_⟩
  · filter_upwards [hhigh.1,hn.eventually hzero.1,hn.eventually hone.1] with j hh h0 h1
    by_cases hg0 : gs j = 0
    · rw [hg0]
      exact h0
    by_cases hg1 : gs j = 1
    · rw [hg1]
      exact h1
    have he : hs j = gs j := max_eq_right (by omega)
    rw [he] at hh
    exact hh
  · apply Metric.tendsto_nhds.mpr
    intro eps heps
    filter_upwards [Metric.tendsto_nhds.mp hhigh.2 eps heps,
      Metric.tendsto_nhds.mp (hzero.2.comp hn) eps heps,
      Metric.tendsto_nhds.mp (hone.2.comp hn) eps heps] with j hh h0 h1
    by_cases hg0 : gs j = 0
    · rw [hg0]
      exact h0
    by_cases hg1 : gs j = 1
    · rw [hg1]
      exact h1
    have he : hs j = gs j := max_eq_right (by omega)
    rw [he] at hh
    exact hh

include MI in
theorem original_simple_cusp_dominated_first_mean (gs ns : ℕ → ℕ)
    (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun j => (gs j : ℝ)/(ns j : ℝ)) atTop (𝓝 0))
    (f : ℝ → ℝ) (T0 B : ℝ) (hf : WP.V5.Spectral.HuangTest f T0 B) :
    (∀ᶠ j in atTop, Integrable (fun X : G.Moduli (gs j) (ns j) (fun _ => 0) =>
      fullStatistic H f X/(ns j : ℝ)) (wpProbability G (gs j) (ns j))) ∧
    Tendsto (fun j => ∫ X : G.Moduli (gs j) (ns j) (fun _ => 0),
      fullStatistic H f X/(ns j : ℝ) ∂wpProbability G (gs j) (ns j)) atTop
      (𝓝 (WP.V5.Stage1.OrbitalEndpoint.criticalSimpleFunctional P G f)) := by
  have hzero : ∀ t : ℝ, T0 < t → f t = 0 :=
    fun t ht => hf.2.2.2.2.2 t (ht.trans_le (le_abs_self t))
  have h := all_genus_simple_jacobian_mean H T MI gs ns hn hz T0 hf.1
    (simpleWaistWeight f) (waist_weight_measurable f hf.2.2.1)
    (huang_waist_jacobian_integrable f T0 B hf T0)
  refine ⟨?_,?_⟩
  · filter_upwards [h.1] with j hj
    simpa only [fullStatistic_eq_simpleSum H f T0 hzero] using hj.div_const (ns j : ℝ)
  · rw [WP.V5.DenseSimple.critical_simple_eq_box P G f T0 hzero]
    convert h.2 using 1
    funext j
    simp only [fullStatistic_eq_simpleSum H f T0 hzero,integral_div]

end WP.V5.FixedSimple
