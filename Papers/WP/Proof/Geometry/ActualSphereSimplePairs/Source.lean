import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.DisjointMean
import Papers.WP.Proof.Spectral.Huang.ActualNonsimpleL2.RealMoment

/-! Centered L2 and L1 for the ORIGINAL bounded physical simple statistic
on spheres. The second moment is supplied by actual pair integration and
the genuine diagonal/intersection reductions, not a moment hypothesis. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open scoped Classical Topology BigOperators
universe u v w z
namespace WP.V5.SphereSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean WP.V5.SimplePairErrors
open WP.V5.Stage1.IntersectingPairs
open WP.V5.DenseSimple WP.V5.FixedSimple WP.V5.NonsimpleL2
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)
  (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

theorem actual_wp_probability_large_cusp (g n : ℕ) (hn : 3 ≤ n) :
    IsProbabilityMeasure (wpProbability G g n) := by
  have hs : WP.Stable g n := by unfold WP.Stable; omega
  apply wpProbability_isProbabilityMeasure G g n hs
  intro hz
  have hpos := WP.V5.CoefficientsVolume.actual_cusp_volume_positive P G g n hs (by omega)
  change 0 < (G.wpMeasure g n (fun _ => 0) univ).toReal at hpos
  rw [hz,ENNReal.toReal_zero] at hpos
  exact (lt_irrefl _ hpos)

include B MI in
theorem original_sphere_bounded_simple_l2_l1 (L : ℝ) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠ n in atTop, Integrable (fun X : G.Moduli 0 n (fun _ => 0) =>
      simpleSum H X L f/(n : ℝ)) (wpProbability G 0 n)) ∧
    Tendsto (fun n => ∫ X : G.Moduli 0 n (fun _ => 0),
      (simpleSum H X L f/(n : ℝ)-∫ t in Icc (0 : ℝ) L,
        f t*t*criticalPlanarDensity P G t)^2 ∂wpProbability G 0 n) atTop (𝓝 0) ∧
    Tendsto (fun n => ∫ X : G.Moduli 0 n (fun _ => 0),
      |simpleSum H X L f/(n : ℝ)-∫ t in Icc (0 : ℝ) L,
        f t*t*criticalPlanarDensity P G t| ∂wpProbability G 0 n) atTop (𝓝 0) := by
  let c : ℝ := ∫ t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t
  let F (n : ℕ) (X : G.Moduli 0 n (fun _ => 0)) := simpleSum H X L f/(n : ℝ)
  have hz : Tendsto (fun n : ℕ => ((0 : ℕ) : ℝ)/(n : ℝ)) atTop (𝓝 0) := by
    simpa only [Nat.cast_zero,zero_div] using (tendsto_const_nhds (x:=(0 : ℝ)))
  have hmean := all_genus_simple_jacobian_mean H T MI (fun _ => 0) id tendsto_id hz
    L hL f hf (bounded_weight_jacobian_integrable L hL f hf C hbound)
  have hdiag := actual_diagonal_cusp_second_scale H T MI (fun _ => 0) id tendsto_id hz
    L hL f hf C hbound
  have hinter := actual_intersecting_cusp_second_scale H T MI A AC B
    (fun _ => 0) id tendsto_id hz L hL f f hf hf C C hbound hbound
  have hsquare := actual_simple_square_eventually_integrable H T MI A AC B
    (fun _ => 0) id tendsto_id hz L hL f hf hf0 C hbound
  dsimp only [id] at hmean hdiag hinter hsquare
  have hdis := original_sphere_disjoint_second_mean H T MI L hL f hf hf0 C hbound
  let U (n : ℕ) :=
    (∫ X : G.Moduli 0 n (fun _ => 0), |diagonalWeightSum H X L f f|
      ∂wpProbability G 0 n)/(n : ℝ)^2 +
    (∫ X : G.Moduli 0 n (fun _ => 0), selectedSum H X L (Disjoint H T)
      (fun x => f (x 0)*f (x 1)) ∂wpProbability G 0 n)/(n : ℝ)^2 +
    (∫ X : G.Moduli 0 n (fun _ => 0), |weightedSum H T X L (fun x => f (x 0)*f (x 1))|
      ∂wpProbability G 0 n)/(n : ℝ)^2
  have hU : Tendsto U atTop (𝓝 (c^2)) := by
    simpa only [U,c,zero_add,add_zero] using (hdiag.2.add hdis).add hinter.2
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hbound 0 ⟨le_rfl,hL⟩)
  have hb : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |f (x 0)*f (x 1)| ≤ C*C := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul (hbound _ ⟨hx.1 0,hx.2 0⟩) (hbound _ ⟨hx.1 1,hx.2 1⟩) (abs_nonneg _) hC
  have hdata : ∀ᶠ n in atTop, IsProbabilityMeasure (wpProbability G 0 n) ∧
      Integrable (F n) (wpProbability G 0 n) ∧
      Integrable (fun X => (F n X)^2) (wpProbability G 0 n) ∧
      (∫ X, (F n X)^2 ∂wpProbability G 0 n) ≤ U n := by
    filter_upwards [hmean.1,hdiag.1,hinter.1,hsquare,eventually_ge_atTop (3 : ℕ)]
      with n hm hd hi hs hn
    have hdi := actual_disjoint_pair_integrable_large_cusp H T MI (g:=0) hn L
      (fun x => f (x 0)*f (x 1)) (by fun_prop)
      (fun x => mul_nonneg (hf0 _) (hf0 _)) (C*C) hb
    refine ⟨actual_wp_probability_large_cusp (G:=G) 0 n hn,hm.div_const _,?_,?_⟩
    · simpa only [F,div_pow] using hs.div_const ((n : ℝ)^2)
    · have hp (X : G.Moduli 0 n (fun _ => 0)) : (simpleSum H X L f)^2 ≤
          |diagonalWeightSum H X L f f| + selectedSum H X L (Disjoint H T)
            (fun x => f (x 0)*f (x 1)) + |weightedSum H T X L (fun x => f (x 0)*f (x 1))| := by
        have he := pairSum_eq_three H T X L (fun x => f (x 0)*f (x 1))
        rw [pairSum_product] at he
        change simpleSum H X L f*simpleSum H X L f =
          diagonalWeightSum H X L f f + selectedSum H X L (Disjoint H T)
            (fun x => f (x 0)*f (x 1)) + weightedSum H T X L (fun x => f (x 0)*f (x 1)) at he
        rw [pow_two,he]
        exact add_le_add (add_le_add (le_abs_self _) le_rfl) (le_abs_self _)
      have he := integral_mono hs ((hd.abs.add hdi).add hi.abs) hp
      have he2 := integral_add (hd.abs.add hdi) hi.abs
      have he1 := integral_add hd.abs hdi
      simp only [Pi.add_apply] at he he2 he1
      rw [he2,he1] at he
      simpa only [F,div_pow,integral_div,U,add_div] using
        div_le_div_of_nonneg_right he (sq_nonneg (n : ℝ))
  have hm : Tendsto (fun n => ∫ X, F n X ∂wpProbability G 0 n) atTop (𝓝 c) := by
    simpa only [F,c,integral_div] using hmean.2
  have h2 := centered_square_tendsto_of_upper (fun n => wpProbability G 0 n) F c U (c^2)
    hm hU le_rfl hdata
  refine ⟨hdata.mono (fun _ h => h.2.1),h2,?_⟩
  apply centered_abs_tendsto_of_square (fun n => wpProbability G 0 n) F c h2
  filter_upwards [hdata] with n hn
  let : IsProbabilityMeasure (wpProbability G 0 n) := hn.1
  exact ⟨hn.1,hn.2.1.aestronglyMeasurable,(centered_square_integral hn.2.1 hn.2.2.1 c).1⟩

end WP.V5.SphereSimple
