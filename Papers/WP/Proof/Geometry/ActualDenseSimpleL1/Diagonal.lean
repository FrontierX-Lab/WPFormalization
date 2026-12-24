import Papers.WP.Proof.Geometry.ActualDenseSimpleL1.Intersections
import Papers.WP.Proof.Geometry.SimplePairMoments.DiagonalLimit

/-! The actual repeated-curve contribution has order n and is therefore
negligible at the n² scale in the cusp-dominated regime. -/
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
noncomputable section
open scoped Topology
universe u v w z
namespace WP.V5.DenseSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs
open WP.V5.Stage1.RegularizedHeat.CuspDenseNonplanar
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u, v} P}
  (H : HyperbolicCurveGeometry.{u, v, w} G)
  (T : MulticurveTopology.{u, v, w, z} G H) (MI : MirzakhaniIntegration G H T)

include T MI in
theorem actual_diagonal_dense_second_scale (gs ns : ℕ → ℕ)
    (hg : Tendsto gs atTop atTop)
    (hd : Tendsto (fun i => (ns i : ℝ) / (gs i : ℝ)) atTop atTop)
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠi in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      diagonalWeightSum H X L f f) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => (∫X : G.Moduli (gs i) (ns i) (fun _ => 0),
      diagonalWeightSum H X L f f ∂wpProbability G (gs i) (ns i)) / (ns i : ℝ)^2)
        atTop (𝓝 0) := by
  refine ⟨diagonalWeightSum_eventually_integrable H T MI gs ns hg L hL f f hf hf
    C C hbound hbound,?_⟩
  have hC : 0 ≤ C := (abs_nonneg _).trans (hbound 0 ⟨le_rfl,hL⟩)
  have hJac : IntegrableOn (fun t : ℝ => (f t*f t)*t) (Icc (0 : ℝ) L) := by
    apply Integrable.mono' (integrable_const (C^2*L))
      ((hf.aestronglyMeasurable.mul hf.aestronglyMeasurable).mul
        measurable_id.aestronglyMeasurable)
    filter_upwards [ae_restrict_mem measurableSet_Icc] with t ht
    change |f t*f t*t| ≤ _
    rw [abs_mul,abs_of_nonneg ht.1,abs_mul]
    have hsq : |f t| * |f t| ≤ C^2 := by
      simpa only [pow_two] using
        mul_le_mul (hbound t ht) (hbound t ht) (abs_nonneg _) hC
    exact mul_le_mul hsq ht.2 ht.1 (sq_nonneg C)
  have ht := theta_zero_nonnegative_simple_real_mean H T MI gs ns
    (hg.eventually_ge_atTop 2) (cusps_tendsto gs ns hg hd)
    (inverse_density_tendsto_zero gs ns hd) L hL (fun t => f t*f t) (hf.mul hf)
    (fun _ => mul_self_nonneg _) hJac
  have hn : Tendsto (fun i => (ns i : ℝ)) atTop atTop :=
    tendsto_natCast_atTop_atTop.comp (cusps_tendsto gs ns hg hd)
  have hlim := ht.mul (tendsto_inv_atTop_zero.comp hn)
  simp only [mul_zero] at hlim
  apply hlim.congr'
  exact Eventually.of_forall (fun i => by
    simp only [diagonalWeightSum_eq_single,Function.comp_def,div_eq_mul_inv,pow_two,
      mul_inv_rev]
    ring)

end WP.V5.DenseSimple
