import Papers.WP.Proof.Geometry.ActualCuspSimplePairErrors.Intersections

/-! The diagonal uses the SAME original simple primitive catalogue;
there is one copy of the actual square weight, with no type cardinality. -/
noncomputable section
set_option autoImplicit false
open scoped Topology
universe u v w z
namespace WP.V5.SimplePairErrors
open Set Filter MeasureTheory WP.External WP.RandomGeometry
open WP.V5.Stage1.SimplePairs WP.V5.Stage1.SimpleFirstMean
open WP.V5.DenseSimple WP.V5.FixedSimple
variable {P : PsiTheory} {G : WeilPeterssonGeometry.{u,v} P}
  (H : HyperbolicCurveGeometry.{u,v,w} G)
  (T : MulticurveTopology.{u,v,w,z} G H) (MI : MirzakhaniIntegration G H T)

include MI in
theorem actual_diagonal_cusp_second_scale (gs ns : ℕ → ℕ)
    (hn : Tendsto ns atTop atTop)
    (hz : Tendsto (fun i => (gs i : ℝ)/(ns i : ℝ)) atTop (𝓝 0))
    (L : ℝ) (hL : 0 ≤ L) (f : ℝ → ℝ) (hf : Measurable f) (C : ℝ)
    (hbound : ∀ t ∈ Icc (0 : ℝ) L, |f t| ≤ C) :
    (∀ᶠ i in atTop, Integrable (fun X : G.Moduli (gs i) (ns i) (fun _ => 0) =>
      diagonalWeightSum H X L f f) (wpProbability G (gs i) (ns i))) ∧
    Tendsto (fun i => (∫ X : G.Moduli (gs i) (ns i) (fun _ => 0),
      |diagonalWeightSum H X L f f| ∂wpProbability G (gs i) (ns i))/(ns i : ℝ)^2)
      atTop (𝓝 0) := by
  have hb := WP.V5.Stage1.SimplePairs.product_test_bound L hL f f C C hbound hbound
  have hJ := bounded_weight_jacobian_integrable L hL (fun t => f t*f t)
    (hf.mul hf) (C*C) hb
  have h := all_genus_simple_jacobian_mean H T MI gs ns hn hz L hL
    (fun t => f t*f t) (hf.mul hf) hJ
  have he {g n : ℕ} (X : G.Moduli g n (fun _ => 0)) :
      diagonalWeightSum H X L f f = simpleSum H X L (fun t => f t*f t) :=
    diagonalWeightSum_eq_single H X L f f
  refine ⟨?_,?_⟩
  · filter_upwards [h.1] with i hi
    simpa only [he] using hi
  · have hnR : Tendsto (fun i => (ns i : ℝ)) atTop atTop :=
      tendsto_natCast_atTop_atTop.comp hn
    have ht := h.2.mul (tendsto_inv_atTop_zero.comp hnR)
    simp only [mul_zero] at ht
    apply ht.congr
    intro i
    have hn0 (X : G.Moduli (gs i) (ns i) (fun _ => 0)) :
        0 ≤ simpleSum H X L (fun t => f t*f t) :=
      Finset.sum_nonneg (fun γ _ => mul_self_nonneg (f (H.length γ)))
    simp_rw [he,abs_of_nonneg (hn0 _)]
    simp only [Function.comp_def,div_eq_mul_inv,pow_two,mul_inv_rev]
    ring

end WP.V5.SimplePairErrors
