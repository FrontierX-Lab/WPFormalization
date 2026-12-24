import Papers.WP.Proof.Local.MarkedSpatialLimit

/-! Conditional Gaussian replacement for bounded word-dependent tests.
The integral is taken on the original finite-tree space. -/
noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
open MeasureTheory Set Filter
open scoped ENNReal Topology

namespace WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
open Common OrdinarySpatialCylinder

variable {J : Type} [Fintype J]

theorem mean_norm (s : MarkedSpatialShape) (hs : originalOrdinaryMarkedWordLaw {s.code} ≠ 0)
    (b : J → ℝ) (p : J → List ℕ) :
    ‖s.mean (markedPathTest b p) []‖ ≤ 1 := by
  rw [mean_as_fin_product,norm_prod]
  refine Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) ?_
  intro i _
  let : IsProbabilityMeasure (markedSiteLaw b p ((s.sites []).get i)) :=
    markedEdge_probability b p _ _ (s.site_positive [] hs i)
  exact norm_charFun_le_one _

def weightedDiff (b : Word → J → ℝ) (p : Word → J → List ℕ) (z : Word → ℂ)
    (t : FiniteTree) : ℂ :=
  let w := ordinaryMarkedWordReadout t
  z w * phaseDiff (b w) (p w) t

theorem measurable_weightedDiff (b : Word → J → ℝ) (p : Word → J → List ℕ)
    (z : Word → ℂ) : Measurable (weightedDiff b p z) := by
  let F (v : Word × FiniteTree) := z v.1 * phaseDiff (b v.1) (p v.1) v.2
  have hF : Measurable F := by
    apply measurable_from_prod_countable_right
    intro w
    have h : Measurable (pathLinearCombination (b w) (p w)) :=
      Finset.measurable_sum _ fun j _ => measurable_const.mul
        (measurable_ordinarySpatialRankLabel (p w j))
    dsimp only [F,phaseDiff]
    fun_prop
  exact hF.comp (measurable_ordinaryMarkedWordReadout.prodMk measurable_id)

theorem weightedDiff_integrable {μ : Measure FiniteTree} [IsFiniteMeasure μ] (A : Set Word)
    (b : Word → J → ℝ) (p : Word → J → List ℕ) (z : Word → ℂ)
    (a : ℝ) (h : ∀ w ∈ A, ∃ s : MarkedSpatialShape, s.code = w ∧
      originalOrdinaryMarkedWordLaw {s.code} ≠ 0 ∧ ‖z w‖ ≤ 1 ∧
      ‖s.mean (markedPathTest (b w) (p w)) [] -
        (Real.exp (-(quadratic (b w) (sharedKernel (p w)) / 2)) : ℂ)‖ ≤ a) :
    IntegrableOn (weightedDiff b p z) (ordinaryMarkedWordReadout ⁻¹' A) μ := by
  apply Integrable.of_bound (measurable_weightedDiff b p z).aestronglyMeasurable (1 + 1 + a)
  filter_upwards [ae_restrict_mem (measurable_ordinaryMarkedWordReadout
    (Set.to_countable A).measurableSet)] with t ht
  let w := ordinaryMarkedWordReadout t
  obtain ⟨s,_,hs,hz,ha⟩ := h w ht
  change ‖z w * phaseDiff (b w) (p w) t‖ ≤ _
  rw [norm_mul,phaseDiff]
  refine (mul_le_of_le_one_left (norm_nonneg _) hz).trans ?_
  refine (norm_sub_le_norm_sub_add_norm_sub _ _ _).trans (add_le_add ?_ ha)
  refine (norm_sub_le _ _).trans (add_le_add ?_ (mean_norm s hs _ _))
  rw [Complex.norm_exp]
  simp

theorem original_projection_average (K L : ℝ) (hK : 0 ≤ K) (D : ℕ → ℕ)
    (hD : ∀ᶠ N in atTop, (D N : ℝ) ≤ K * Real.sqrt N)
    (A : ℕ → Set Word) (b : ℕ → Word → J → ℝ)
    (p : ℕ → Word → J → List ℕ) (z : ℕ → Word → ℂ)
    (hA : ∀ᶠ N in atTop, ∀ w ∈ A N, ∃ s : MarkedSpatialShape, s.code = w ∧
      originalOrdinaryMarkedWordLaw {s.code} ≠ 0 ∧ s.code ∉ exceptional K N (D N) ∧
      ‖z N w‖ ≤ 1 ∧ normSum (b N w) ≤ L / (N : ℝ) ^ ((1 : ℝ) / 4) ∧
      (∀ j, p N w j ∈ s.cylinder.rankPaths) ∧ (∀ j, (p N w j).length ≤ D N)) :
    Tendsto (fun N => ∫ t in ordinaryMarkedWordReadout ⁻¹' A N,
      weightedDiff (b N) (p N) (z N) t ∂ChildLaw.conditionedChild N) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hA,eventually_gt_atTop 0,projection_uniform J K L hK D hD _ (half_pos hε)]
    with N hN hn hu
  rw [dist_zero_right]
  have hh (w : Word) (hw : w ∈ A N) : ∃ s : MarkedSpatialShape, s.code = w ∧
      originalOrdinaryMarkedWordLaw {s.code} ≠ 0 ∧ ‖z N w‖ ≤ 1 ∧
      ‖s.mean (markedPathTest (b N w) (p N w)) [] -
        (Real.exp (-(quadratic (b N w) (sharedKernel (p N w)) / 2)) : ℂ)‖ ≤ ε / 2 := by
    obtain ⟨s,he,hs,hg,hz,hb,hp,hd⟩ := hN w hw
    exact ⟨s,he,hs,hz,(hu s hs hg _ hb _ hp hd).le⟩
  let := ChildLaw.conditionedChild_probability N hn
  refine lt_of_le_of_lt (integrate_projection N hn (A N) (b N) (p N) (z N) _
    (half_pos hε).le ?_ (weightedDiff_integrable _ _ _ _ _ hh)) (half_lt_self hε)
  intro w hw
  obtain ⟨s,he,_,hz,he'⟩ := hh w hw
  exact ⟨s,he,hz,he'⟩

end WP.V5.Brownian.BC.OrdinaryOffspring.MarkedSpatialShape
