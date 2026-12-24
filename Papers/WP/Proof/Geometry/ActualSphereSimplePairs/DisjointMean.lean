import Papers.WP.Proof.Geometry.ActualSphereSimplePairs.Weighted

/-! The complete actual sphere disjoint-pair expectation, with its true
WP mass and n² normalization, converges to the square of the actual first
mean. All finite cusp allocations have already been summed. -/
noncomputable section
set_option autoImplicit false
open scoped Classical Topology BigOperators
universe u v w z
namespace WP.V5.SphereSimple
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs WP.V5.SimplePairErrors
open WP.V5.Stage1.RegularizedHeat.HeatExpectation
open WP.V5.Stage1.RegularizedHeat.CuspDenseLimit
variable {P : WP.PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include MI in
theorem original_sphere_disjoint_normalized_integral {n : ℕ} (hn : 3 ≤ n)
    (L : ℝ) (F : (Fin 2 → ℝ) → ℝ) (hF : Measurable F)
    (hF0 : ∀ x, 0 ≤ F x) (C : ℝ)
    (hbound : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |F x| ≤ C) :
    (∫ X : G.Moduli 0 n (fun _ => 0), selectedSum H X L (Disjoint H T) F
      ∂wpProbability G 0 n)/(n : ℝ)^2 =
      ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L), F x*pairPolynomialDensity T n x*(x 0*x 1) := by
  have hI (o : T.Orbit 0 n 2) :=
    (actual_cut_weight_integrable (G:=G) (T.cut o) L F hF C hbound).const_mul (T.coefficient o).toReal
  have hsum : (∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L),
      ∑ o : T.Orbit 0 n 2, (T.coefficient o).toReal*
        (F x*actualCutVolumePolynomial G (T.cut o) x*(x 0*x 1))) =
      ∑ o : T.Orbit 0 n 2, (T.coefficient o).toReal*
        ∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L),
          F x*actualCutVolumePolynomial G (T.cut o) x*(x 0*x 1) := by
    rw [integral_finsetSum _ (fun o _ => hI o)]
    simp_rw [integral_const_mul]
  rw [actual_disjoint_pair_real_integral H T MI hn L F hF hF0 C hbound,
    ←hsum,←integral_const_mul,←integral_div]
  apply integral_congr_ae
  exact Eventually.of_forall (fun x => by
    dsimp only
    have he : (∑ o : T.Orbit 0 n 2, (T.coefficient o).toReal*
        (F x*actualCutVolumePolynomial G (T.cut o) x*(x 0*x 1))) =
        F x*(∑ o : T.Orbit 0 n 2, (T.coefficient o).toReal*
          actualCutVolumePolynomial G (T.cut o) x)*(x 0*x 1) := by
      rw [Finset.mul_sum,Finset.sum_mul]
      apply Finset.sum_congr rfl
      intro o _
      ring
    rw [he]
    unfold pairPolynomialDensity
    ring)

theorem critical_pair_product_integral (L : ℝ) (f : ℝ → ℝ) :
    (∫ x in Icc (0 : Fin 2 → ℝ) (fun _ => L), (f (x 0)*f (x 1))*
      (criticalPlanarDensity P G (x 0)*criticalPlanarDensity P G (x 1))*(x 0*x 1)) =
      (∫ t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)^2 := by
  have hset : Icc (0 : Fin 2 → ℝ) (fun _ => L) =
      Set.univ.pi (fun _ : Fin 2 => Icc (0 : ℝ) L) := by
    ext x
    simp only [mem_Icc,mem_univ_pi,Pi.le_def]
    exact forall_and.symm
  have hfun : (fun x : Fin 2 → ℝ => (f (x 0)*f (x 1))*
      (criticalPlanarDensity P G (x 0)*criticalPlanarDensity P G (x 1))*(x 0*x 1)) =
      fun x => ∏ i : Fin 2, f (x i)*(x i)*criticalPlanarDensity P G (x i) := by
    funext x
    rw [Fin.prod_univ_two]
    ring
  rw [hfun,hset,volume_pi,Measure.restrict_pi_pi,
    integral_fintype_prod_eq_pow (fun t : ℝ => f t*t*criticalPlanarDensity P G t),Fintype.card_fin]

include MI in
theorem original_sphere_disjoint_second_mean (L : ℝ) (hL : 0 ≤ L)
    (f : ℝ → ℝ) (hf : Measurable f) (hf0 : ∀ t, 0 ≤ f t) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    Tendsto (fun n => (∫ X : G.Moduli 0 n (fun _ => 0),
      selectedSum H X L (Disjoint H T) (fun x => f (x 0)*f (x 1))
        ∂wpProbability G 0 n)/(n : ℝ)^2) atTop
      (𝓝 ((∫ t in Icc (0 : ℝ) L, f t*t*criticalPlanarDensity P G t)^2)) := by
  have hC : 0 ≤ C := (abs_nonneg (f 0)).trans (hbound 0 ⟨le_rfl,hL⟩)
  have hb : ∀ x ∈ Icc (0 : Fin 2 → ℝ) (fun _ => L), |f (x 0)*f (x 1)| ≤ C*C := by
    intro x hx
    rw [abs_mul]
    exact mul_le_mul (hbound _ ⟨hx.1 0,hx.2 0⟩) (hbound _ ⟨hx.1 1,hx.2 1⟩)
      (abs_nonneg _) hC
  have ht := sphere_pair_weighted_integral_limit T L hL
    (fun x => f (x 0)*f (x 1)) (by fun_prop) (C*C) hb
  rw [critical_pair_product_integral] at ht
  apply ht.congr'
  filter_upwards [eventually_ge_atTop (3 : ℕ)] with n hn
  exact (original_sphere_disjoint_normalized_integral H T MI hn L
    (fun x => f (x 0)*f (x 1)) (by fun_prop)
    (fun x => mul_nonneg (hf0 _) (hf0 _)) (C*C) hb).symm

end WP.V5.SphereSimple
