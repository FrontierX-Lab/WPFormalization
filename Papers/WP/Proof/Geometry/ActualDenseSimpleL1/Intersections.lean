import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Growth
import Papers.WP.Proof.Spectral.ActualCuspDenseNonplanar.ThetaZeroSimpleMean
import Papers.WP.Proof.Geometry.IntersectingSimplePairRemainder.Mean

/-! Actual intersecting simple pairs at the cusp-dominated scale.
The existing uniform geometric neighbour bound is combined with the
proved ALL-type first mean, not with a hypothetical variance input. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.External.ShortFillingGeometry WP.External.HyperbolicPacking WP.V5.Local.Joint
open WP.V5.Stage1.SimpleFirstMean WP.V5.Stage1.IntersectingPairs
open WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
theorem actual_simple_count_mean_dense (gs ns : ℕ → ℕ) (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) :
    Tendsto (fun i => (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      simpleSum H X L (fun _ => (1 : ℝ)) ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ))
      atTop (𝓝 (∫t in Icc (0 : ℝ) L, t*criticalPlanarDensity P G t)) := by
  have ht := theta_zero_nonnegative_simple_real_mean H T MI gs ns
    (hg.eventually_ge_atTop 2) (cusps_tendsto gs ns hg hd)
    (inverse_density_tendsto_zero gs ns hd) L hL (fun _ => (1 : ℝ)) measurable_const
    (fun _ => by norm_num) (by simpa only [one_mul,Function.id_def] using
      (continuous_id.integrableOn_Icc : IntegrableOn (fun t : ℝ => t) (Icc (0 : ℝ) L)))
  simpa only [one_mul] using ht

variable (A : AmbientRealization H) (AC : AmbientCurveCompatibility A T)
  (B : SourceBundle A AC.complete_domain)

include B MI in
/-- The complete original intersecting-pair term is integrable and
o(n²). All original bounded signed length tests are admitted. -/
theorem actual_intersecting_dense_second_scale (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f1 f2 : ℝ → ℝ) (hf1 : Measurable f1)
    (hf2 : Measurable f2) (C1 C2 : ℝ)
    (h1 : ∀ t ∈ Icc (0 : ℝ) L, |f1 t| ≤ C1)
    (h2 : ∀ t ∈ Icc (0 : ℝ) L, |f2 t| ≤ C2) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1)))
        (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |weightedSum H T X L (fun x => f1 (x 0)*f2 (x 1))|
        ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)^2) atTop (𝓝 0) := by
  obtain ⟨K, N, hN⟩ := weighted_mean_bound H T A AC B MI L hL
  have hevent := hg.eventually_ge_atTop N
  refine ⟨?_,?_⟩
  · filter_upwards [hevent] with i hi
    exact (hN (gs i) hi (ns i) f1 f2 hf1 hf2 C1 C2 h1 h2).1
  · have hn : Tendsto (fun i => (ns i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp (cusps_tendsto gs ns hg hd)
    have ht := ((actual_simple_count_mean_dense H T MI gs ns hg hd L hL).mul
      (tendsto_inv_atTop_zero.comp hn)).const_mul ((K : ℝ)*(C1*C2))
    simp only [mul_zero] at ht
    have hup : Tendsto (fun i => (((K : ℝ)*(C1*C2))*
        (∫X : G.Moduli (gs i) (ns i) (fun _ => 0), simpleSum H X L (fun _ => 1)
          ∂wpProbability G (gs i) (ns i))) / (ns i : ℝ)^2) atTop (𝓝 0) := by
      apply ht.congr
      intro i
      simp only [Function.comp_def,div_eq_mul_inv,pow_two,mul_inv_rev]
      ring
    apply squeeze_zero' (Eventually.of_forall (fun i =>
      div_nonneg (integral_nonneg (fun X => abs_nonneg _)) (by positivity))) ?_ hup
    filter_upwards [hevent] with i hi
    exact div_le_div_of_nonneg_right
      (hN (gs i) hi (ns i) f1 f2 hf1 hf2 C1 C2 h1 h2).2 (by positivity)

end WP.V5.DenseSimple
