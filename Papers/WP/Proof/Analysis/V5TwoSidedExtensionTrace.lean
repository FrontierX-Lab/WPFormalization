import Papers.WP.Proof.Analysis.V5TwoSidedFirstRoot

noncomputable section
namespace WP.Analysis.V5
open Set Filter
open scoped Topology

/-- The identity theorem propagates an actual real analytic trace from the
physical right interval into the whole real neighborhood, including its left side. -/
lemma analytic_extension_two_sided_trace (f : ℝ → ℝ) (F : ℂ → ℂ) (Y b : ℝ)
    (hY : Y < b) (hf : AnalyticAt ℝ f Y) (hF : AnalyticAt ℂ F (Y:ℂ))
    (hphysical : ∀ t ∈ Ico Y b, F (t:ℂ) = (f t:ℂ)) :
    (fun t : ℝ => F (t:ℂ)) =ᶠ[𝓝 Y] (fun t => (f t:ℂ)) := by
  obtain ⟨G,hG,hGr⟩ := WP.Analysis.realAnalyticAt_complex_germ f Y hf
  have hright : ∀ᶠ t : ℝ in 𝓝[>] Y, F (t:ℂ) = G (t:ℂ) := by
    filter_upwards [self_mem_nhdsWithin,
      (eventually_lt_nhds hY).filter_mono nhdsWithin_le_nhds,
      hGr.filter_mono nhdsWithin_le_nhds] with t ht htb hGt
    exact (hphysical t ⟨ht.le,htb⟩).trans hGt.symm
  have ht : Tendsto (fun t : ℝ => (t:ℂ)) (𝓝[>] Y) (𝓝[≠] (Y:ℂ)) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨Complex.continuous_ofReal.continuousAt.tendsto.mono_left nhdsWithin_le_nhds,?_⟩
    filter_upwards [self_mem_nhdsWithin] with t ht
    simp only [mem_compl_iff,mem_singleton_iff]
    exact_mod_cast ne_of_gt ht
  have hEq : F =ᶠ[𝓝 (Y:ℂ)] G :=
    (hF.frequently_eq_iff_eventually_eq hG).mp (ht.frequently hright.frequently)
  have hEqR : (fun t : ℝ => F (t:ℂ)) =ᶠ[𝓝 Y] (fun t => G (t:ℂ)) :=
    (Complex.continuous_ofReal.tendsto Y).eventually hEq
  exact hEqR.trans hGr

lemma actual_first_root_extension_two_sided_trace (R : ℂ → ℂ) (Y : ℝ)
    (hY : Y ∈ Ico (0:ℝ) WP.y₀) (hR : AnalyticAt ℂ R (Y:ℂ))
    (hr : ∀ t ∈ Ico (0:ℝ) WP.y₀, R (t:ℂ) = (WP.r t:ℂ)) :
    (fun t : ℝ => R (t:ℂ)) =ᶠ[𝓝 Y] (fun t => (WP.r t:ℂ)) := by
  apply analytic_extension_two_sided_trace WP.r R Y WP.y₀ hY.2
    (first_root_real_analytic_on_open_domain Y (WP.Analysis.stationaryParameterDomain_contains Y hY)) hR
  intro t ht
  exact hr t ⟨hY.1.trans ht.1,ht.2⟩

end WP.Analysis.V5
