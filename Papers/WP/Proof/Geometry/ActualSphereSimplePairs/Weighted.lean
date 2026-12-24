import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Integral

/-! Bounded Borel testing of the COMPLETE actual sphere pair density.
The polynomial is only an extension for analysis; its equality to the
original cut kernel is proved on the actual physical orthant. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology BigOperators
universe u v w z
namespace WP.V5.SphereSimple
open Set Filter MeasureTheory WP.External
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
open WP.V5.Stage1.RegularizedHeat.HeatExpectation
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  {H : HyperbolicCurveGeometry.{u,v,w} G} (T : MulticurveTopology.{u,v,w,z} G H)

def pairPolynomialDensity (n : ℕ) (x : Fin 2 → ℝ) : ℝ :=
  (∑ o : T.Orbit 0 n 2, (T.coefficient o).toReal*actualCutVolumePolynomial G (T.cut o) x)/
    cuspVolume G 0 n/(n : ℝ)^2

theorem pairPolynomialDensity_continuous (n : ℕ) : Continuous (pairPolynomialDensity T n) := by
  have hc : Continuous (fun x : Fin 2 → ℝ => ∑ o : T.Orbit 0 n 2,
      (T.coefficient o).toReal*actualCutVolumePolynomial G (T.cut o) x) := by
    apply continuous_finsetSum
    intro o _
    exact continuous_const.mul (actualCutVolumePolynomial_continuous G (T.cut o))
  exact (hc.div_const _).div_const _

theorem actual_pairDensity_eq_polynomial (n : ℕ) (x : Fin 2 → ℝ) (hx : ∀ e, 0 ≤ x e) :
    pairDensity T n x=pairPolynomialDensity T n x := by
  unfold pairDensity pairPolynomialDensity
  congr 2
  apply Finset.sum_congr rfl
  intro o _
  rw [volumeProduct_eq_actualCutVolumePolynomial G (T.cut o) (T.cut_stable o) x hx]

theorem polynomial_pair_density_uniform (L : ℝ) (hL : 0 ≤ L) :
    TendstoUniformlyOn (fun n => pairPolynomialDensity T n)
      (fun x : Fin 2 → ℝ => criticalPlanarDensity P G (x 0)*criticalPlanarDensity P G (x 1))
      atTop (Icc (0 : Fin 2 → ℝ) (fun _ => L)) := by
  apply (actual_sphere_pair_density_uniform T L hL).congr
  exact Eventually.of_forall (fun n x hx => actual_pairDensity_eq_polynomial T n x hx.1)

theorem sphere_pair_weighted_integral_limit (L : ℝ) (hL : 0 ≤ L)
    (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F) (C : ℝ)
    (hbound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    Tendsto (fun n => ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L),
      F x*pairPolynomialDensity T n x*(x 0*x 1)) atTop
      (𝓝 (∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L), F x*
        (criticalPlanarDensity P G (x 0)*criticalPlanarDensity P G (x 1))*(x 0*x 1))) := by
  have hu := polynomial_pair_density_uniform T L hL
  have hc := hu.continuousOn (Frequently.of_forall (fun n =>
    (pairPolynomialDensity_continuous T n).continuousOn))
  obtain ⟨B,hB⟩ := isCompact_Icc.bddAbove_image hc.norm
  have htarg : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L),
      ‖criticalPlanarDensity P G (x 0)*criticalPlanarDensity P G (x 1)‖ ≤ max 1 B :=
    fun x hx => (hB ⟨x,hx,rfl⟩).trans (le_max_right _ _)
  have hb := (uniformContinuous_norm.comp_tendstoUniformlyOn hu).eventually_forall_le
    (show max 1 B < max 1 B+1 by linarith) htarg
  let M : ℝ := max 1 C*(max 1 B+1)*(max 1 L)^2
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => M)
  · exact Eventually.of_forall (fun n =>
      ((hF.aestronglyMeasurable.mul (pairPolynomialDensity_continuous T n).aestronglyMeasurable).mul
        (show Continuous (fun x : Fin 2 → ℝ => x 0*x 1) by fun_prop).aestronglyMeasurable))
  · filter_upwards [hb] with n hn
    filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    change ‖F x*pairPolynomialDensity T n x*(x 0*x 1)‖ ≤ M
    simp only [norm_mul,Real.norm_eq_abs]
    have hJ : |x 0*x 1| ≤ (max 1 L)^2 := by
      rw [abs_mul,abs_of_nonneg (hx.1 0),abs_of_nonneg (hx.1 1),pow_two]
      exact mul_le_mul ((hx.2 0).trans (le_max_right _ _)) ((hx.2 1).trans (le_max_right _ _))
        (hx.1 1) (zero_le_one.trans (le_max_left _ _))
    exact mul_le_mul (mul_le_mul ((hbound x hx).trans (le_max_right _ _)) (hn x hx)
      (abs_nonneg _) (zero_le_one.trans (le_max_left _ _))) (by simpa only [abs_mul] using hJ)
        (mul_nonneg (abs_nonneg _) (abs_nonneg _)) (by positivity)
  · exact (continuous_const : Continuous (fun _ : Fin 2 → ℝ => M)).integrableOn_Icc
  · filter_upwards [ae_restrict_mem measurableSet_Icc] with x hx
    exact ((hu.tendsto_at hx).const_mul (F x)).mul_const (x 0*x 1)

end WP.V5.SphereSimple
