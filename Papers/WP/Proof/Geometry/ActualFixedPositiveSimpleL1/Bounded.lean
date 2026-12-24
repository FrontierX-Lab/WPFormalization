import Papers.WP.Proof.Geometry.ActualFixedPositiveSimpleL1.FiniteL1
import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Bounded

set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology BigOperators
universe u v w z
namespace WP.V5.PositiveFixedSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.RegularizedHeat.CuspDenseLimit WP.V5.DenseSimple
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G) (T : MulticurveTopology.{u,v,w,z} G H)
  (MI : MirzakhaniIntegration G H T) (A : AmbientRealization H)
  (AC : AmbientCurveCompatibility A T) (B : SourceBundle A AC.complete_domain)

include B MI in
theorem original_bounded_simple_fixed_l1 (g : ℕ) (hg : 1≤g)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f)
    (hf0 : ∀ t, 0 ≤ f t) (C : ℝ) (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli g i (fun _ => 0) =>
      simpleSum H X L f / (i : ℝ)) (wpProbability G g i)) ∧
    Tendsto (fun i => ∫X : G.Moduli g i (fun _ => 0),
      |simpleSum H X L f / (i : ℝ) -
        ∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t|
        ∂wpProbability G g i) atTop (𝓝 0) := by
  have hJac := bounded_weight_jacobian_integrable L hL f hf C hbound
  have hMean := WP.V5.FixedSimple.all_genus_simple_jacobian_mean H T MI (fun _=>g) id
    tendsto_id (tendsto_const_div_atTop_nhds_zero_nat (g:ℝ)) L hL f hf hJac
  dsimp only [id] at hMean
  have hFullInt := hMean.1
  have hFullMean := hMean.2
  have hInt : ∀ᶠi in atTop, Integrable (fun X : G.Moduli g i (fun _ => 0) =>
      simpleSum H X L f / (i : ℝ)) (wpProbability G g i) :=
    hFullInt.mono (fun _ hi => hi.div_const _)
  refine ⟨hInt,?_⟩
  apply nonnegative_approximation_l1 (fun i => wpProbability G g i)
    (fun i X => simpleSum H X L f / (i : ℝ))
    (fun K i X => finiteCapStatistic H K L f X / (i : ℝ))
    (∫t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)
    (fun K => ∑k ∈ Finset.range K, capLimit P k L f)
    ((eventually_ge_atTop (3:ℕ)).mono (fun n hn=>actual_wp_probability_large_cusp (G:=G) g n hn)) hInt
    (by simpa only [integral_div] using hFullMean)
  · intro K
    exact (actual_finite_cap_fixed_l1 H T MI A AC B g hg K L hL f hf hf0
      C hbound).1
  · intro K
    exact Eventually.of_forall (fun i X => div_le_div_of_nonneg_right
      (finiteCapStatistic_le_original_simple H K L f hf0 X) (Nat.cast_nonneg _))
  · intro K
    simpa only [capLimit,integral_div] using
      (actual_finite_cap_first_mean H T MI g hg K L hL f hf hf0 C hbound).2
  · intro K
    exact (actual_finite_cap_fixed_l1 H T MI A AC B g hg K L hL f hf hf0
      C hbound).2
  · exact critical_cap_prefix_integral_limit P G L f hf hf0 hJac

end WP.V5.PositiveFixedSimple
