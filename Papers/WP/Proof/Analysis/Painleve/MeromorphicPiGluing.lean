import Papers.WP.Proof.Analysis.Painleve.MeromorphicPiNormalization

noncomputable section
namespace WP.Analysis.MeromorphicContinuation
open Set Filter
open scoped Topology

/-- The actual function assembled from two agreeing meromorphic representatives. -/
def glue (U : Set ℂ) (f g : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ U then f z else g z

theorem glue_eqOn_left (U : Set ℂ) (f g : ℂ → ℂ) : EqOn (glue U f g) f U := by
  intro z hz
  simp [glue, hz]

theorem glue_eqOn_right {U V : Set ℂ} {f g : ℂ → ℂ} (he : EqOn f g (U ∩ V)) :
    EqOn (glue U f g) g V := by
  intro z hz
  by_cases hzU : z ∈ U
  · simpa [glue, hzU] using he ⟨hzU,hz⟩
  · simp [glue, hzU]

theorem glue_germ_left {U : Set ℂ} {f g : ℂ → ℂ} (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) : glue U f g =ᶠ[𝓝 z] f :=
  Filter.eventually_of_mem (hU.mem_nhds hz) (glue_eqOn_left U f g)

theorem glue_germ_right {U V : Set ℂ} {f g : ℂ → ℂ} (hV : IsOpen V)
    (he : EqOn f g (U ∩ V)) {z : ℂ} (hz : z ∈ V) : glue U f g =ᶠ[𝓝 z] g :=
  Filter.eventually_of_mem (hV.mem_nhds hz) (glue_eqOn_right he)

/-- Canonical meromorphic normal form is preserved by actual open gluing. -/
theorem glue_normal_form {U V : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (he : EqOn f g (U ∩ V))
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g V) :
    MeromorphicNFOn (glue U f g) (U ∪ V) := by
  intro z hz
  rcases hz with hz | hz
  · exact (meromorphicNFAt_congr (glue_germ_left hU hz)).mpr (hf hz)
  · exact (meromorphicNFAt_congr (glue_germ_right hV he hz)).mpr (hg hz)

/-- The original differential equation is preserved at every analytic point of
the union. No differential equation is spuriously required at a genuine pole. -/
theorem glue_pi_ode {U V : Set ℂ} {f g : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (he : EqOn f g (U ∩ V))
    (hf : ∀ z ∈ U, AnalyticAt ℂ f z → deriv (deriv f) z = 6 * f z ^ 2 - 6*z)
    (hg : ∀ z ∈ V, AnalyticAt ℂ g z → deriv (deriv g) z = 6 * g z ^ 2 - 6*z) :
    ∀ z ∈ U ∪ V, AnalyticAt ℂ (glue U f g) z →
      deriv (deriv (glue U f g)) z = 6 * glue U f g z ^ 2 - 6*z := by
  intro z hz ha
  rcases hz with hz | hz
  · have hh := glue_germ_left (f := f) (g := g) hU hz
    have hfa := (analyticAt_congr hh).mp ha
    rw [hh.deriv.deriv_eq, hh.eq_of_nhds]
    exact hf z hz hfa
  · have hh := glue_germ_right hV he hz
    have hga := (analyticAt_congr hh).mp ha
    rw [hh.deriv.deriv_eq, hh.eq_of_nhds]
    exact hg z hz hga

/-- A common genuine germ suffices to glue canonical PI solutions across a
connected overlap, with exact preservation on both complete old domains. -/
theorem glue_from_common_germ {U V : Set ℂ} {f g : ℂ → ℂ} {p : ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (hc : IsPreconnected (U ∩ V)) (hp : p ∈ U ∩ V)
    (hf : MeromorphicNFOn f U) (hg : MeromorphicNFOn g V) (he : f =ᶠ[𝓝 p] g)
    (hfode : ∀ z ∈ U, AnalyticAt ℂ f z → deriv (deriv f) z = 6 * f z ^ 2 - 6*z)
    (hgode : ∀ z ∈ V, AnalyticAt ℂ g z → deriv (deriv g) z = 6 * g z ^ 2 - 6*z) :
    MeromorphicNFOn (glue U f g) (U ∪ V) ∧
    EqOn (glue U f g) f U ∧ EqOn (glue U f g) g V ∧
    ∀ z ∈ U ∪ V, AnalyticAt ℂ (glue U f g) z →
      deriv (deriv (glue U f g)) z = 6 * glue U f g z ^ 2 - 6*z := by
  have hfg : EqOn f g (U ∩ V) := eqOn_of_germ (fun _ hz => hf hz.1)
    (fun _ hz => hg hz.2) hc hp he
  exact ⟨glue_normal_form hU hV hfg hf hg, glue_eqOn_left U f g,
    glue_eqOn_right hfg, glue_pi_ode hU hV hfg hfode hgode⟩

end WP.Analysis.MeromorphicContinuation
