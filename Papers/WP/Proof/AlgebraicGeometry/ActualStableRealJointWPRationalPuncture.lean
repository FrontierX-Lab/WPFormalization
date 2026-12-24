import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalTopology

/-! Removability and the obstruction to disc uniformization at a single puncture. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false
open Set Filter Metric IsManifold
open scoped Topology Manifold ContDiff
namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
namespace Physical.Holonomy.Goldman.Periods.Filling

variable {M : Type} [TopologicalSpace M] [T2Space M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ) ∞ M]

omit [T2Space M] in
theorem puncture_limit (p : M) (f : M → ℂ)
    (hd : ∀ x, x ≠ p → ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x)
    (hb : ∀ x, ‖f x‖ ≤ 1) : ∃ a, Tendsto f (𝓝[≠] p) (𝓝 a) := by
  let D := chartAt ℂ p
  have hp : p ∈ D.source := mem_chart_source ℂ p
  have ht : D p ∈ D.target := D.map_source hp
  let F := f ∘ D.symm
  have hd' : ∀ᶠ z in 𝓝[≠] D p, DifferentiableAt ℂ F z := by
    filter_upwards [D.symm.eventually_ne_nhdsWithin ht,
      mem_nhdsWithin_of_mem_nhds (D.open_target.mem_nhds ht)] with z hz h
    rw [D.left_inv hp] at hz
    have hu := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
      (chart_mem_maximalAtlas p) h
    exact ((hd _ hz).comp z hu).contDiffAt.differentiableAt (by simp)
  have hb' : IsBoundedUnder (· ≤ ·) (𝓝[≠] D p) (fun z => ‖F z - F (D p)‖) := by
    refine isBoundedUnder_of_eventually_le (a := 2) (Eventually.of_forall fun z => ?_)
    exact (norm_sub_le _ _).trans
      ((add_le_add (hb _) (hb _)).trans (by norm_num : (1 : ℝ) + 1 ≤ 2))
  have h := Complex.tendsto_limUnder_of_differentiable_on_punctured_nhds_of_bounded_under
    hd' hb'
  have ht' : Tendsto D (𝓝[≠] p) (𝓝[≠] D p) :=
    tendsto_nhdsWithin_iff.mpr ⟨(D.continuousAt hp).tendsto.mono_left nhdsWithin_le_nhds,
      D.eventually_ne_nhdsWithin hp⟩
  refine ⟨_, (h.comp ht').congr' ?_⟩
  filter_upwards [mem_nhdsWithin_of_mem_nhds (D.open_source.mem_nhds hp)] with z hz
  exact congrArg f (D.left_inv hz)

theorem no_disc [CompactSpace M] (p : M) (g : punctured p → ℂ)
    (hd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ g) (hr : Set.range g = ball 0 1) : False := by
  classical
  let f : M → ℂ := fun x => if h : x ≠ p then g ⟨x, h⟩ else 0
  have hf (x : punctured p) : f x = g x := dite_eq_left x.property
  have hb (x : M) : ‖f x‖ ≤ 1 := by
    by_cases hx : x ≠ p
    · have h : f x ∈ ball (0 : ℂ) 1 := hr ▸ show f x ∈ range g from ⟨⟨x, hx⟩, (hf _).symm⟩
      exact (mem_ball_zero_iff.mp h).le
    · simp [f, not_ne_iff.mp hx]
  have hd' (x : M) (hx : x ≠ p) : ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x := by
    apply (contMDiffAt_subtype_iff (U := punctured p) (x := ⟨x, hx⟩) (f := f)).mp
    exact (hd _).congr_of_eventuallyEq (Eventually.of_forall hf)
  obtain ⟨a, ha⟩ := puncture_limit p f hd' hb
  let F := Function.update f p a
  have hF : Continuous F := by
    apply continuous_iff_continuousAt.mpr
    intro x
    by_cases hx : x = p
    · subst x
      exact continuousAt_update_same.mpr ha
    apply (hd' _ hx).continuousAt.congr
    filter_upwards [isOpen_compl_singleton.eventually_mem hx] with y hy
    exact (Function.update_of_ne hy _ _).symm
  have hu : closedBall (0 : ℂ) 1 ⊆ range F := by
    rw [← closure_ball (0 : ℂ) (by norm_num : (1 : ℝ) ≠ 0), ← hr]
    apply closure_minimal _ (isCompact_range hF).isClosed
    rintro _ ⟨z, rfl⟩
    exact ⟨z, (Function.update_of_ne z.property _ _).trans (hf z)⟩
  have he (z : ℂ) (hz : ‖z‖ = 1) : a = z := by
    obtain ⟨x, rfl⟩ := hu (mem_closedBall_zero_iff.mpr hz.le)
    by_cases hx : x = p
    · simp [hx, F]
    have h : F x ∈ ball (0 : ℂ) 1 := by
      rw [← hr]
      exact ⟨⟨x, hx⟩, (hf ⟨x, hx⟩).symm.trans (Function.update_of_ne hx a f).symm⟩
    exact ((mem_ball_zero_iff.mp h).ne hz).elim
  exact (by norm_num : (1 : ℂ) ≠ -1) ((he 1 (by simp)).symm.trans (he (-1) (by simp)))

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
