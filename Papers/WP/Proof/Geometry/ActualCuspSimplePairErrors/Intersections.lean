import Papers.WP.Proof.Geometry.ActualCuspDominatedSimpleMean.FirstMean
import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Mean

/-! Actual intersecting simple pairs at n² scale for arbitrary genus,
including spheres. The original geometric neighbour bound is universal;
eventual integrability is supplied by the actual all-genus first mean. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
universe u v w z
namespace WP.V5.SimplePairErrors
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
open WP.V5.Stage1.IntersectingPairs WP.V5.Stage1.PositivePlanar.Weighted
open WP.V5.DenseSimple WP.V5.FixedSimple
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
theorem actual_intersecting_cusp_second_scale (gs ns : ℕ → ℕ)
    (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun i => (gs i : ℝ)/(ns i : ℝ)) atTop (𝓝 0))
    (L : ℝ) (hL : 0 ≤ L) (f1 f2 : ℝ → ℝ) (hf1 : Measurable f1)
    (hf2 : Measurable f2) (C1 C2 : ℝ)
    (h1 : ∀ t ∈ Icc (0 : ℝ) L, |f1 t| ≤ C1)
    (h2 : ∀ t ∈ Icc (0 : ℝ) L, |f2 t| ≤ C2) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1)))
        (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1))|
        ∂wpProbability G (gs i) (ns i))/(ns i : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨K,hK⟩ := uniform_pointwise_bound H T A AC L hL
  have hJ1 := bounded_weight_jacobian_integrable L hL f1 hf1 C1 h1
  have hJ2 := bounded_weight_jacobian_integrable L hL f2 hf2 C2 h2
  have hb12 := product_test_bound L hL f1 f2 C1 C2 h1 h2
  have hJ12 := bounded_weight_jacobian_integrable L hL (fun t => f1 t*f2 t)
    (hf1.mul hf2) (C1*C2) hb12
  have hm1 := all_genus_simple_jacobian_mean H T MI gs ns hn hz L hL f1 hf1 hJ1
  have hm2 := all_genus_simple_jacobian_mean H T MI gs ns hn hz L hL f2 hf2 hJ2
  have hm12 := all_genus_simple_jacobian_mean H T MI gs ns hn hz L hL
    (fun t => f1 t*f2 t) (hf1.mul hf2) hJ12
  have hmc := all_genus_simple_jacobian_mean H T MI gs ns hn hz L hL
    (fun _ => (1 : ℝ)) measurable_const
    (by simpa only [one_mul,Function.id_def] using
      (continuous_id.integrableOn_Icc : IntegrableOn (fun t : ℝ => t) (Icc (0 : ℝ) L)))
  have hC1 : 0 ≤ C1 := (abs_nonneg (f1 0)).trans (h1 0 ⟨le_rfl,hL⟩)
  have hpair : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L),
      |f1 (x 0)*f2 (x 1)| ≤ C1*C2 := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul (h1 _ ⟨hx.1 0,hx.2 0⟩) (h2 _ ⟨hx.1 1,hx.2 1⟩)
      (abs_nonneg _) hC1
  have hevent : ∀ᶠ i in atTop,
      Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1)))
          (wpProbability G (gs i) (ns i)) ∧
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
        |weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1))|
          ∂wpProbability G (gs i) (ns i)) ≤
        ((K : ℝ)*(C1*C2))*(∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          simpleSum H X L (fun _ => 1) ∂wpProbability G (gs i) (ns i)) := by
    filter_upwards [hm1.1,hm2.1,hm12.1,hmc.1,hn.eventually_ge_atTop 3] with i hi1 hi2 hi12 hic hni
    have hst : WP.Stable (gs i) (ns i) := by unfold WP.Stable; omega
    have hp (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :
        |weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1))| ≤
          ((K : ℝ)*(C1*C2))*simpleSum H X L (fun _ => 1) :=
      hK (gs i) (ns i) X (B.regularity (gs i) (ns i) hst X) _ _ hpair
    have hmd : AEStronglyMeasurable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        selectedSum H X L (WP.V5.Stage1.SimplePairs.Disjoint H T)
          (fun x => f1 (x 0)*f2 (x 1))) (wpProbability G (gs i) (ns i)) :=
      (disjoint_real_measurable H T MI (g:=gs i) (n:=ns i) L
      (fun x => f1 (x 0)*f2 (x 1)) (by fun_prop)).aestronglyMeasurable
    have hmw : AEStronglyMeasurable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1)))
          (wpProbability G (gs i) (ns i)) := by
      simp_rw [weightedSum_product_diff]
      exact ((hi1.aestronglyMeasurable.mul hi2.aestronglyMeasurable).sub
        hi12.aestronglyMeasurable).sub hmd
    have hi : Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
        weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1)))
          (wpProbability G (gs i) (ns i)) := by
      apply Integrable.mono' (hic.const_mul ((K : ℝ)*(C1*C2))) hmw
      exact Eventually.of_forall (fun X => by rw [Real.norm_eq_abs]; exact hp X)
    refine ⟨hi,?_⟩
    calc
      _ ≤ ∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
          ((K : ℝ)*(C1*C2))*simpleSum H X L (fun _ => 1)
            ∂wpProbability G (gs i) (ns i) := integral_mono hi.abs (hic.const_mul _) hp
      _ = _ := integral_const_mul _ _
  refine ⟨hevent.mono (fun _ h => h.1),?_⟩
  have hnR : Tendsto (fun i => (ns i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp hn
  have ht := (hmc.2.mul (tendsto_inv_atTop_zero.comp hnR)).const_mul ((K : ℝ)*(C1*C2))
  simp only [mul_zero] at ht
  have hup : Tendsto (fun i => ((K : ℝ)*(C1*C2))*
      (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0), simpleSum H X L (fun _ => 1)
        ∂wpProbability G (gs i) (ns i))/(ns i : ℝ)^2) atTop (𝓝 0) := by
    apply ht.congr
    intro i
    simp only [Function.comp_def,div_eq_mul_inv,pow_two,mul_inv_rev]
    ring
  apply squeeze_zero' (Eventually.of_forall (fun i =>
    div_nonneg (integral_nonneg (fun X => abs_nonneg _)) (sq_nonneg _))) ?_ hup
  filter_upwards [hevent] with i hi
  exact div_le_div_of_nonneg_right hi.2 (sq_nonneg _)

end WP.V5.SimplePairErrors
