import Papers.WP.Proof.RandomGeometry.V5BCNative.SourceOriginEscape.Unbounded

/-! Ordinary scalar multiplication on the literal cadlag path and original
coordinate sigma removes dependence of Source escape on which positive
Brownian normalization was selected by a previous OWN theorem. -/
noncomputable section
open MeasureTheory ProbabilityTheory Set
open scoped NNReal
namespace WP.V5.Brownian.BC.WPQStarClassCoupling
open Common WP.Probability.SpineClassicalProposal

def scalePath (c : ℝ) (x : Path) : Path :=
  ⟨fun t => c*x.val t,x.cadlag.continuous_comp (g := fun z : ℝ => c*z)
    (continuous_const.mul continuous_id)⟩

@[fun_prop] theorem measurable_scalePath (c : ℝ) : Measurable (scalePath c) := by
  apply measurable_comap_iff.mpr
  apply Measurable.of_eval
  intro t
  have hv : Measurable (fun x : Path => x.val t) :=
    (measurable_pi_apply t).comp (Measurable.of_comap_le le_rfl)
  exact measurable_const.mul hv

theorem actual_source_escape_of_any_positive_scale (σ : ℝ) (hσ : 0<σ)
    (θ : SpineType) (S : ClassicalSpineSource θ)
    (ΩB : Type) [MeasurableSpace ΩB] (νB : Measure ΩB) [IsProbabilityMeasure νB]
    (B : ℝ≥0 → ΩB → ℝ) (hB : IsBrownianReal B νB)
    (Z : ΩB → Path) (hZ : AEMeasurable Z νB)
    (hr : ∀ᵐ ω ∂νB,∀ t : Time,(Z ω).val t=σ*B ⟨t.val,t.property.1⟩ ω) :
    ∀ᵐ w ∂S.probability,∀ M : ℝ,∃ k : ℕ,trajectoryLabel w.val k<M := by
  obtain ⟨τ,_hτ,he⟩ := SourceOriginEscape.actual_source_labels_unbounded_below
  let W : ΩB → Path := fun ω => scalePath (τ/σ) (Z ω)
  have hW : AEMeasurable W νB := (measurable_scalePath _).comp_aemeasurable hZ
  have hrW : ∀ᵐ ω ∂νB,∀ t : Time,(W ω).val t=τ*B ⟨t.val,t.property.1⟩ ω := by
    filter_upwards [hr] with ω hω t
    change (τ/σ)*(Z ω).val t=_
    rw [hω t]
    field_simp [hσ.ne']
  exact he θ S ΩB νB B hB W hW hrW

end WP.V5.Brownian.BC.WPQStarClassCoupling
