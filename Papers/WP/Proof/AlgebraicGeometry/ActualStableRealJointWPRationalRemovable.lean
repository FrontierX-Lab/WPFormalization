import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointWPRationalTopology

/-! Analytic continuation over an omitted point of compact Riemann surfaces. -/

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

variable {N : Type} [TopologicalSpace N] [T2Space N] [ChartedSpace ℂ N]
  [IsManifold 𝓘(ℂ) ∞ N]

omit [T2Space M] [T2Space N] in
theorem removable_at (p : M) (f : M → N)
    (h : ContinuousAt f p) (hd : ∀ᶠ x in 𝓝[≠] p, ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ∞ f x) :
    ContMDiffAt 𝓘(ℂ) 𝓘(ℂ) ω f p := by
  let D := chartAt ℂ p
  let E := chartAt ℂ (f p)
  let F := E ∘ f ∘ D.symm
  have hp : p ∈ D.source := mem_chart_source ℂ p
  have ht : D p ∈ D.target := D.map_source hp
  have he : D.symm (D p) = p := D.left_inv hp
  have hv : f (D.symm (D p)) ∈ E.source := he.symm ▸ mem_chart_source ℂ (f p)
  have hg : ContinuousAt (f ∘ D.symm) (D p) :=
    h.comp_of_eq (D.symm.continuousAt ht) he
  have hc : ContinuousAt F (D p) := ContinuousAt.comp (f := f ∘ D.symm)
    (E.continuousAt hv) hg
  have ha : AnalyticAt ℂ F (D p) := by
    apply Complex.analyticAt_of_differentiable_on_punctured_nhds_of_continuousAt _ hc
    have hD : Tendsto D.symm (𝓝[≠] D p) (𝓝[≠] p) := by
      have ht' : Tendsto D.symm (𝓝[≠] D p) (𝓝[≠] D.symm (D p)) :=
        tendsto_nhdsWithin_iff.mpr
          ⟨(D.symm.continuousAt ht).tendsto.mono_left nhdsWithin_le_nhds,
            D.symm.eventually_ne_nhdsWithin ht⟩
      rwa [he] at ht'
    filter_upwards [hD.eventually hd, mem_nhdsWithin_of_mem_nhds (D.open_target.mem_nhds ht),
      mem_nhdsWithin_of_mem_nhds (hg.eventually (E.open_source.eventually_mem hv))]
      with z hz hd' he'
    have hu := contMDiffAt_symm_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
      (chart_mem_maximalAtlas p) hd'
    have hw := contMDiffAt_of_mem_maximalAtlas (I := 𝓘(ℂ)) (n := ∞)
      (chart_mem_maximalAtlas (f p)) he'
    exact (hw.comp (f := f ∘ D.symm) z (hz.comp z hu)).contDiffAt.differentiableAt (by simp)
  refine contMDiffAt_iff.mpr ⟨h, ?_⟩
  change ContDiffWithinAt ℂ ω F _ (D p)
  exact ha.contDiffAt.contDiffWithinAt

omit [T2Space N] in
theorem removable (p : M) (f : M → N)
    (h : Continuous f) (hd : ContMDiff 𝓘(ℂ) 𝓘(ℂ) ∞ (fun x : punctured p => f x)) :
    ContMDiff 𝓘(ℂ) 𝓘(ℂ) ω f := by
  intro x
  apply removable_at x f h.continuousAt
  have ha : ∀ᶠ t in 𝓝[≠] x, t ≠ p := by
    by_cases hx : x = p
    · subst x
      exact self_mem_nhdsWithin
    exact mem_nhdsWithin_of_mem_nhds (isOpen_compl_singleton.mem_nhds hx)
  filter_upwards [ha] with z hz
  exact (contMDiffAt_subtype_iff (U := punctured p) (x := ⟨z, hz⟩) (f := f)).mp (hd _)

end Physical.Holonomy.Goldman.Periods.Filling
end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint
