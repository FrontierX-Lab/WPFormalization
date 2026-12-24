import Papers.WP.Proof.Local.WindowConjugation.TV

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory Filter
open scoped Topology
namespace WP.V5.Local.WindowConjugation
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.WindowProjective WP.V5.Local.WindowLaw
open WP.V5.Local.Factorial.TVProof

/-- A TRUE OWN limit passage. Actual prelimit invariance and actual-window TV
convergence are visible mathematical premises, not new Source/result fields.
No claim of proving prelimit Haar right-invariance is made by this statement. -/
theorem conjugation_invariant_of_actual_window_tv_limits
    (ρ : ℕ → Measure SurfaceGroup) [∀ k, IsFiniteMeasure (ρ k)]
    (η : Measure SurfaceGroup) [IsFiniteMeasure η] (h : PSL2)
    (hInv : ∀ k, (ρ k).map (fun Γ => reframedSurface Γ h)=ρ k)
    (ht : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => actualFullWindow Γ N))
      (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) :
    η.map (fun Γ => reframedSurface Γ h)=η := by
  apply surface_law_eq_of_full_window_laws_eq
  intro N
  obtain ⟨M,hM⟩ := exists_nat_ge ((N : ℝ)+2*displacement h)
  have hnew : Tendsto (fun k => totalVariationDistance
      (((ρ k).map (fun Γ => reframedSurface Γ h)).map (fun Γ => actualFullWindow Γ N))
      ((η.map (fun Γ => reframedSurface Γ h)).map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0) :=
    squeeze_zero (fun _ => totalVariationDistance_nonneg _ _)
      (fun k => conjugated_window_tv_le (ρ k) η h M N hM) (ht M)
  simp only [hInv] at hnew
  exact event_tv_limit_unique (fun k => (ρ k).map (fun Γ => actualFullWindow Γ N)) _ _ hnew (ht N)
end WP.V5.Local.WindowConjugation
