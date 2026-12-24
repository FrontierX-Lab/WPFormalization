import Papers.WP.Proof.Local.FullWindowLaws.Uniqueness

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
namespace WP.V5.Local.WindowLaw
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.WindowGroup
open WP.V5.Local.Statements

theorem surface_law_eq_of_full_window_laws_eq {μ ν : Measure SurfaceGroup}
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hm : ∀ n : ℕ, μ.map (fun Γ => actualFullWindow Γ n) =
      ν.map (fun Γ => actualFullWindow Γ n)) : μ=ν := by
  apply fullWindowsMeasurableEquiv.map_measurableEquiv_injective
  change μ.map actualWindows = ν.map actualWindows
  apply coherent_law_eq_of_window_laws_eq
  intro n
  have he : Measurable (fun W : ValidWindows => W.val n) :=
    (measurable_pi_apply n).comp measurable_subtype_coe
  simpa only [Measure.map_map he measurable_actual_windows,Function.comp_def,actualWindows] using hm n

/-- A pushforward of an EXISTING coherent full-window law. This definition
asserts neither existence of its input law nor a prelimit Cauchy estimate. -/
def reconstructedGroupLaw (μ : Measure ValidWindows) : Measure SurfaceGroup := μ.map surfaceMap

theorem reconstructedGroupLaw_isProbability (μ : Measure ValidWindows)
    [IsProbabilityMeasure μ] : IsProbabilityMeasure (reconstructedGroupLaw μ) := by
  exact (Measure.isProbabilityMeasure_map_iff measurable_reconstructed_surface.aemeasurable).mpr
    inferInstance

theorem reconstructed_group_window_law (μ : Measure ValidWindows) (n : ℕ) :
    (reconstructedGroupLaw μ).map (fun Γ => actualFullWindow Γ n) =
      μ.map (fun W => W.val n) := by
  rw [reconstructedGroupLaw,Measure.map_map (measurable_actual_full_window n)
    measurable_reconstructed_surface]
  congr 1
  funext W
  exact congrArg (fun V : ValidWindows => V.val n) (actual_windows_of_reconstructed W)

theorem reconstructed_group_law_unique (μ : Measure ValidWindows) (ν : Measure SurfaceGroup)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν]
    (hn : ∀ n : ℕ, ν.map (fun Γ => actualFullWindow Γ n) = μ.map (fun W => W.val n)) :
    ν = reconstructedGroupLaw μ := by
  let : IsFiniteMeasure (reconstructedGroupLaw μ) := Measure.isFiniteMeasure_map μ surfaceMap
  apply surface_law_eq_of_full_window_laws_eq
  intro n
  exact (hn n).trans (reconstructed_group_window_law μ n).symm

/-- The complete actual quotient of the SAME group law; no uniform-area law
on an infinite quotient and no arbitrary representative selector are used. -/
def reconstructedQuotientLaw (C : QuotientClassicalGeometry) (μ : Measure ValidWindows) :
    Measure (HyperbolicClass C) := (reconstructedGroupLaw μ).map (hyperbolicQuotientClass C)

theorem reconstructed_quotient_law_eq (C : QuotientClassicalGeometry) (μ : Measure ValidWindows) :
    reconstructedQuotientLaw C μ = μ.map (reconstructedClass C) := by
  exact Measure.map_map (measurable_hyperbolicQuotientClass C) measurable_reconstructed_surface

theorem reconstructedQuotientLaw_isProbability (C : QuotientClassicalGeometry)
    (μ : Measure ValidWindows) [IsProbabilityMeasure μ] :
    IsProbabilityMeasure (reconstructedQuotientLaw C μ) := by
  let := reconstructedGroupLaw_isProbability μ
  exact (Measure.isProbabilityMeasure_map_iff
    (measurable_hyperbolicQuotientClass C).aemeasurable).mpr inferInstance

end WP.V5.Local.WindowLaw
