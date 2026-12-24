import Papers.WP.Proof.Local.WindowProbability.WindowLimits
import Papers.WP.Proof.Local.WindowProbability.Classical.ProjectiveExtension

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open MeasureTheory Filter
open scoped Topology
namespace WP.V5.Local.WindowProbability
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial WP.V5.Local.TupleIntegral
open WP.V5.Local.WindowGroup WP.V5.Local.WindowLaw WP.V5.Local.WindowSupport WP.V5.Local.WindowProjective

/-- All coherence and realizability are DERIVED from actual prelimit groups
and TV convergence. Only the normal standard-Borel product extension is used
externally. The resulting law is on actual closed/discrete/torsion-free groups. -/
theorem exists_actual_group_tv_limit_of_primitive_cauchy (ρ : ℕ → Measure SurfaceGroup)
    (hρ : ∀ k, IsProbabilityMeasure (ρ k))
    (hC : ∀ N : ℕ, ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
        ((ρ l).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) < ε) :
    ∃ η : Measure SurfaceGroup, IsProbabilityMeasure η ∧
      ∀ N, Tendsto (fun k => totalVariationDistance
        ((ρ k).map (fun Γ => actualFullWindow Γ N))
        (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0) := by
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  let : StandardBorelSpace (Configuration PSL2) := Classical.actualConfiguration_standardBorel
  obtain ⟨ν,hν,ht⟩ := exists_full_window_tv_limits_of_primitive_cauchy ρ hρ hC
  let (N : ℕ) : IsProbabilityMeasure (ν N) := hν N
  have hproj : IsProjectiveMeasureFamily (α := fun _ : ℕ => Configuration PSL2) (directedJointLaw ν) :=
    directedJointLaw_projective ν fun _ _ hnm => full_window_limit_consistency ρ ν ht hnm
  obtain ⟨μ,_hμprob,hμ⟩ := Classical.countable_probability_extension (Configuration PSL2)
    (directedJointLaw ν) (directedJointLaw_isProbability ν hν) hproj
  obtain ⟨hη,hmarg⟩ := actual_group_law_of_tv_limit_extension ρ ν hν ht μ hμ
  refine ⟨decodedGroupMeasure μ,hη,fun N => ?_⟩
  rw [hmarg N]
  exact ht N

theorem actual_group_tv_limit_unique (ρ : ℕ → Measure SurfaceGroup)
    [∀ k, IsFiniteMeasure (ρ k)] (η θ : Measure SurfaceGroup)
    [IsFiniteMeasure η] [IsFiniteMeasure θ]
    (hη : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => actualFullWindow Γ N)) (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0))
    (hθ : ∀ N : ℕ, Tendsto (fun k => totalVariationDistance
      ((ρ k).map (fun Γ => actualFullWindow Γ N)) (θ.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0)) :
    η=θ := by
  apply surface_law_eq_of_full_window_laws_eq
  intro N
  exact event_tv_limit_unique (fun k => (ρ k).map (fun Γ => actualFullWindow Γ N)) _ _ (hη N) (hθ N)

/-- This is a genuine unique probability law under an explicit statistical
Cauchy premise, not a new interface or a claim the paper estimate is proved. -/
theorem existsUnique_actual_group_tv_limit_of_primitive_cauchy (ρ : ℕ → Measure SurfaceGroup)
    (hρ : ∀ k, IsProbabilityMeasure (ρ k))
    (hC : ∀ N : ℕ, ∀ ε : ℝ, 0<ε → ∃ K : ℕ, ∀ k l : ℕ, K≤k → K≤l →
      totalVariationDistance ((ρ k).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ)))
        ((ρ l).map (fun Γ => primitiveConfigurationExact Γ (N : ℝ))) < ε) :
    ∃! η : Measure SurfaceGroup, IsProbabilityMeasure η ∧
      ∀ N, Tendsto (fun k => totalVariationDistance
        ((ρ k).map (fun Γ => actualFullWindow Γ N))
        (η.map (fun Γ => actualFullWindow Γ N))) atTop (𝓝 0) := by
  let (k : ℕ) : IsProbabilityMeasure (ρ k) := hρ k
  obtain ⟨η,hη,ht⟩ := exists_actual_group_tv_limit_of_primitive_cauchy ρ hρ hC
  refine ⟨η,⟨hη,ht⟩,?_⟩
  rintro θ ⟨hθ,hs⟩
  let : IsProbabilityMeasure η := hη
  let : IsProbabilityMeasure θ := hθ
  exact actual_group_tv_limit_unique ρ θ η hs ht
end WP.V5.Local.WindowProbability
