import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.LiteralRelativeRegularTraceAssembly

/-! The compact physical windows give the open trace neighborhoods
needed to glue the original analytic family. -/

noncomputable section
set_option autoImplicit false

open Set Filter
open WP.V5.Spectral.ModelZeta
open scoped NNReal Topology

namespace WP.V5.Spectral.SchulzeExact

/-- An actual relative trace on a parameter window restricts to an open
neighborhood while preserving its original real Euler readout. -/
theorem exists_open_actual_relative_trace_of_window (F : NormalSourceFamily) (s₀ : ℝ≥0)
    (w : ℝ) (T : Set ℝ≥0) (hT : T ∈ 𝓝 s₀) (R : T → ℂ → ℂ)
    (hA : ∀ t, AnalyticOnNhd ℂ (R t) (rightHalfPlane (1 / 2)))
    (hC : Continuous (fun p : T × rightHalfPlane (1 / 2) => R p.1 p.2.val))
    (hRead : ∀ (t : T) (r : ℝ), 1 < r → R t (r : ℂ) =
      actualInitialGreenRegularLogTrace F t.val r / (2 * (r : ℂ) - 1) -
        actualInitialGreenRegularLogTrace F t.val w / (2 * (w : ℂ) - 1)) :
    ∃ (U : Set ℝ≥0), IsOpen U ∧ s₀ ∈ U ∧
      ∃ (L : U → ℂ → ℂ),
        (∀ t, AnalyticOnNhd ℂ (L t) (rightHalfPlane (1 / 2))) ∧
        Continuous (fun p : U × rightHalfPlane (1 / 2) => L p.1 p.2.val) ∧
        ∀ (t : U) (r : ℝ), 1 < r → L t (r : ℂ) =
          actualInitialGreenRegularLogTrace F t.val r / (2 * (r : ℂ) - 1) -
            actualInitialGreenRegularLogTrace F t.val w / (2 * (w : ℂ) - 1) := by
  obtain ⟨U,hUT,hU,hs₀⟩ := mem_nhds_iff.mp hT
  let j (t : U) : T := ⟨t.val,hUT t.property⟩
  have hj : Continuous j := continuous_subtype_val.subtype_mk _
  exact ⟨U,hU,hs₀,R ∘ j,fun t => hA (j t),hC.comp
    ((hj.comp continuous_fst).prodMk continuous_snd),fun t r hr => hRead (j t) r hr⟩

end WP.V5.Spectral.SchulzeExact
