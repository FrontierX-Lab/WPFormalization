import Papers.WP.Proof.RandomGeometry.V5BCNative.RootPrefixDelta.TailCap

/-! The bounded positive excess tends to zero at every literal finite root
mass M. Dominated convergence uses the SAME complete-root law, retaining all
angles, colors, vertex/corner/area point and all finite other children. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped ENNReal Topology
namespace WP.V5.Brownian.BC.RootPrefixDelta
open Common VertexRoot StarFactor NativeLawClosure GrowingPrefixTV RawRootDecorationTV

theorem actual_residual_delta_eventual_bound :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      ∀ τ : ℝ, 0 < τ → ∀ᶠ n : ℕ in atTop,
        residualPrefixError (floorSqrtDepth δ) n ≤ C*δ+τ := by
  obtain ⟨C,hC,hcap⟩ := actual_fixed_mass_delta_eventual_bound
  refine ⟨C,hC,?_⟩
  intro δ hδ hδ1
  let := native_infiniteCompleteDecorationLaw_probability
  let F : ℕ → CompleteDecoration → ℝ := fun n d =>
    max (residualPrefixCost halfType (floorSqrtDepth δ) n (completeSideMass d)-C*δ) 0
  have hF0 : ∀ n d, 0 ≤ F n d := fun _ _ => le_max_right _ _
  have hF1 : ∀ n d, F n d ≤ 1 := by
    intro n d
    exact max_le (by linarith [(residualPrefixCost_unit_bounds halfType (floorSqrtDepth δ) n
      (completeSideMass d)).2,mul_nonneg hC.le hδ.le]) zero_le_one
  have hFm : ∀ n, Measurable (F n) := fun n =>
    ((measurable_residualPrefixCost halfType (floorSqrtDepth δ) n).sub measurable_const).max
      measurable_const
  have hFi : ∀ n, Integrable (F n) infiniteCompleteDecorationLaw := fun n =>
    (integrable_const (1 : ℝ)).mono' (hFm n).aestronglyMeasurable
      (Eventually.of_forall (fun d => by
        rw [Real.norm_eq_abs,abs_of_nonneg (hF0 n d)]
        exact hF1 n d))
  have hFlim : ∀ d, Tendsto (fun n => F n d) atTop (𝓝 (0 : ℝ)) := by
    intro d
    rw [Metric.tendsto_nhds]
    intro ε hε
    filter_upwards [hcap halfType δ hδ hδ1 (completeSideMass d) (ε/2) (by positivity)] with n hn
    rw [Real.dist_eq,sub_zero,abs_of_nonneg (hF0 n d)]
    exact lt_of_le_of_lt (max_le (by linarith) (by positivity : (0 : ℝ)≤ε/2))
      (half_lt_self hε)
  have hD := tendsto_integral_of_dominated_convergence
    (μ := infiniteCompleteDecorationLaw) (fun _ : CompleteDecoration => (1 : ℝ))
    (fun n => (hFm n).aestronglyMeasurable) (integrable_const (1 : ℝ))
    (fun n => Eventually.of_forall (fun d => by
      rw [Real.norm_eq_abs,abs_of_nonneg (hF0 n d)]
      exact hF1 n d)) (Eventually.of_forall hFlim)
  have hD0 : Tendsto (fun n => ∫ d, F n d ∂infiniteCompleteDecorationLaw) atTop (𝓝 (0 : ℝ)) := by
    simpa only [integral_zero] using hD
  intro τ hτ
  filter_upwards [(tendsto_order.mp hD0).2 τ hτ] with n hn
  have hc : Integrable (fun d : CompleteDecoration =>
      residualPrefixCost halfType (floorSqrtDepth δ) n (completeSideMass d))
      infiniteCompleteDecorationLaw := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_residualPrefixCost halfType (floorSqrtDepth δ) n).aestronglyMeasurable ?_
    exact Eventually.of_forall (fun d => by
      rw [Real.norm_eq_abs,abs_of_nonneg (residualPrefixCost_unit_bounds halfType
        (floorSqrtDepth δ) n (completeSideMass d)).1]
      exact (residualPrefixCost_unit_bounds halfType (floorSqrtDepth δ) n (completeSideMass d)).2)
  have hb := integral_mono hc ((integrable_const (C*δ)).add (hFi n)) (fun d =>
    show residualPrefixCost halfType (floorSqrtDepth δ) n (completeSideMass d)≤C*δ+F n d by
      have h := le_max_left (residualPrefixCost halfType (floorSqrtDepth δ) n
        (completeSideMass d)-C*δ) (0 : ℝ)
      linarith)
  simp only [Pi.add_apply] at hb
  rw [integral_add (integrable_const (C*δ)) (hFi n)] at hb
  simp only [integral_const,probReal_univ,one_smul] at hb
  exact hb.trans (by linarith)

theorem actual_residual_delta_limsup :
    ∃ C : ℝ, 0 < C ∧ ∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      Filter.limsup (residualPrefixError (floorSqrtDepth δ)) atTop ≤ C*δ := by
  obtain ⟨C,hC,hbound⟩ := actual_residual_delta_eventual_bound
  refine ⟨C,hC,?_⟩
  intro δ hδ hδ1
  apply le_of_forall_pos_le_add
  intro τ hτ
  have hn : ∀ n, 0 ≤ residualPrefixError (floorSqrtDepth δ) n := fun n =>
    integral_nonneg (fun d =>
      (residualPrefixCost_unit_bounds halfType (floorSqrtDepth δ) n (completeSideMass d)).1)
  exact Filter.limsup_le_of_le
    (Filter.isCoboundedUnder_le_of_le atTop hn) (hbound δ hδ hδ1 τ hτ)

end WP.V5.Brownian.BC.RootPrefixDelta
