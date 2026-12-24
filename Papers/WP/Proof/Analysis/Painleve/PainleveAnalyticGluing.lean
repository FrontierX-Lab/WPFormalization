import Papers.WP.Proof.Analysis.Painleve.PainleveAnalyticUniqueness

noncomputable section
namespace WP.Analysis.PainleveLocal
open Set Filter
open scoped Topology

/-- Actual gluing of two functions on their overlapping open domains. -/
def glue (U : Set ℂ) (u v : ℂ → ℂ) (z : ℂ) : ℂ := by
  classical
  exact if z ∈ U then u z else v z

theorem glue_eqOn_left (U : Set ℂ) (u v : ℂ → ℂ) : EqOn (glue U u v) u U := by
  intro z hz
  simp [glue, hz]

theorem glue_eqOn_right {U V : Set ℂ} {u v : ℂ → ℂ} (he : EqOn u v (U ∩ V)) :
    EqOn (glue U u v) v V := by
  intro z hz
  by_cases hzU : z ∈ U
  · simpa [glue, hzU] using he ⟨hzU, hz⟩
  · simp [glue, hzU]

theorem glue_eventuallyEq_left {U : Set ℂ} {u v : ℂ → ℂ} (hU : IsOpen U)
    {z : ℂ} (hz : z ∈ U) : glue U u v =ᶠ[𝓝 z] u :=
  Filter.eventually_of_mem (hU.mem_nhds hz) (glue_eqOn_left U u v)

theorem glue_eventuallyEq_right {U V : Set ℂ} {u v : ℂ → ℂ} (hV : IsOpen V)
    (he : EqOn u v (U ∩ V)) {z : ℂ} (hz : z ∈ V) : glue U u v =ᶠ[𝓝 z] v :=
  Filter.eventually_of_mem (hV.mem_nhds hz) (glue_eqOn_right he)

/-- Analyticity of the actual glued function on the union. -/
theorem glue_analytic {U V : Set ℂ} {u v : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (he : EqOn u v (U ∩ V))
    (hu : AnalyticOnNhd ℂ u U) (hv : AnalyticOnNhd ℂ v V) :
    AnalyticOnNhd ℂ (glue U u v) (U ∪ V) := by
  intro z hz
  rcases hz with hz | hz
  · exact (hu z hz).congr (glue_eventuallyEq_left hU hz).symm
  · exact (hv z hz).congr (glue_eventuallyEq_right hV he hz).symm

/-- The exact original differential equation is preserved by the gluing. -/
theorem glue_ode {U V : Set ℂ} {u v : ℂ → ℂ}
    (hU : IsOpen U) (hV : IsOpen V) (he : EqOn u v (U ∩ V))
    (huode : ∀ z ∈ U, deriv (deriv u) z = 6 * u z ^ 2 - 6 * z)
    (hvode : ∀ z ∈ V, deriv (deriv v) z = 6 * v z ^ 2 - 6 * z) :
    ∀ z ∈ U ∪ V, deriv (deriv (glue U u v)) z = 6 * glue U u v z ^ 2 - 6 * z := by
  intro z hz
  rcases hz with hz | hz
  · have hh := glue_eventuallyEq_left (u := u) (v := v) hU hz
    rw [hh.deriv.deriv_eq, hh.eq_of_nhds]
    exact huode z hz
  · have hh := glue_eventuallyEq_right hV he hz
    rw [hh.deriv.deriv_eq, hh.eq_of_nhds]
    exact hvode z hz

end WP.Analysis.PainleveLocal
