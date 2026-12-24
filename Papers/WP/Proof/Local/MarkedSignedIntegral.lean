import Papers.WP.Proof.Local.MarkedSignedMeasurable

/-! Compare bounded complex tests on the original law using an arbitrary exceptional set. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology unitInterval
namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common VertexRoot CyclicReroot WP.V5.Brownian.BC.Geometry OrdinarySpatialCylinder

theorem bounded_test_difference {μ : Measure FiniteTree} [IsProbabilityMeasure μ]
    {F G : FiniteTree → ℂ} (hF : Measurable F) (hG : Measurable G)
    (hf : ∀ t, ‖F t‖ ≤ 1) (hg : ∀ t, ‖G t‖ ≤ 1)
    (A : Set FiniteTree) {v : ℝ} (hv : 0 ≤ v) (h : ∀ t ∉ A, ‖F t - G t‖ ≤ v) :
    ‖(∫ t, F t ∂μ) - ∫ t, G t ∂μ‖ ≤ v + μ.real A * 2 := by
  have hi : Integrable F μ :=
    Integrable.of_bound hF.aestronglyMeasurable 1 (ae_of_all _ hf)
  have hj : Integrable G μ :=
    Integrable.of_bound hG.aestronglyMeasurable 1 (ae_of_all _ hg)
  let B := toMeasurable μ A
  have hm : MeasurableSet B := measurableSet_toMeasurable _ _
  let R : FiniteTree → ℝ := B.indicator fun _ => 2
  have hr : Integrable R μ := (integrable_const _).indicator hm
  have hb (t : FiniteTree) : ‖F t - G t‖ ≤ v + R t := by
    by_cases ht : t ∈ B
    · rw [show R t = 2 from indicator_of_mem ht _]
      linarith [norm_sub_le (F t) (G t), hf t,hg t]
    rw [show R t = 0 from indicator_of_notMem ht _,add_zero]
    exact h t fun ht' => ht (subset_toMeasurable μ _ ht')
  rw [← integral_sub hi hj]
  refine (norm_integral_le_of_norm_le ((integrable_const _).add hr) (ae_of_all _ hb)).trans ?_
  change (∫ t, v + R t ∂μ) ≤ _
  rw [integral_add (integrable_const _) hr,integral_const]
  unfold R
  rw [integral_indicator hm,setIntegral_const,probReal_univ,one_smul,smul_eq_mul,
    show μ.real B = μ.real A by unfold Measure.real B; rw [measure_toMeasurable]]

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
