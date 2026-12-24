import Papers.WP.Proof.Analysis.Painleve.PainleveCutoffInactive

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Metric
open scoped NNReal

/-- For arbitrary finite complex Cauchy data and an arbitrary finite line, an
actual original PI trajectory exists up to the line endpoint or its first value
threshold. The proof constructs a global cutoff trajectory and proves that no
cutoff has acted on this entire prefix. -/
theorem exists_original_trajectory_until_value_threshold (A T : ℝ≥0) (z₀ d : ℂ)
    (w₀ : ℂ × ℂ) (hA : ‖w₀.1‖<(A : ℝ)) :
    ∃ τ∈Icc 0 (T : ℝ), (0<(T : ℝ) → 0<τ) ∧ ∃ α : ℝ → ℂ × ℂ,
      α 0=w₀ ∧ ContinuousOn α (Icc 0 τ) ∧
      (∀ t∈Icc 0 τ, HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc 0 τ) t) ∧
      (∀ t∈Icc 0 τ, ‖(α t).1‖≤A) ∧
      (∀ t∈Ico 0 τ, ‖(α t).1‖<A) ∧
      (τ=T ∨ ‖(α τ).1‖=A) ∧
      ∀ t∈Icc 0 τ,
        ‖stateEnergy (z₀+(t : ℂ)*d) (α t)‖≤‖stateEnergy z₀ w₀‖+12*A*‖d‖*t := by
  obtain ⟨α,h₀,hcont,hα,_hmove⟩ := exists_cutoff_trajectory (stateRadius A T z₀ d w₀) T z₀ d w₀
  have hinit : ‖(α 0).1‖<(A : ℝ) := by rwa [h₀]
  have hvaluecont : ContinuousOn (fun t => ‖(α t).1‖) (Icc 0 (T : ℝ)) := hcont.fst.norm
  suffices ∃ τ∈Icc 0 (T : ℝ), (0<(T : ℝ) → 0<τ) ∧
      (∀ t∈Icc 0 τ, ‖(α t).1‖≤A) ∧ (∀ t∈Ico 0 τ, ‖(α t).1‖<A) ∧
      (τ=T ∨ ‖(α τ).1‖=A) by
    obtain ⟨τ,hτ,hτpos,hvalue,hstrict,hend⟩ := this
    have hsub : Icc (0 : ℝ) τ ⊆ Icc 0 (T : ℝ) := Icc_subset_Icc le_rfl hτ.2
    have hode := original_ode_of_value_bound hτ h₀ (hcont.mono hsub)
      (fun t ht => (hα t (hsub ht)).mono hsub) hvalue
    refine ⟨τ,hτ,hτpos,α,h₀,hcont.mono hsub,hode,hvalue,hstrict,hend,?_⟩
    intro t ht
    simpa only [h₀] using line_energy_bound hτ.1 hode hvalue ht
  by_cases hhit : ∃ t∈Icc 0 (T : ℝ), (A : ℝ)≤‖(α t).1‖
  · obtain ⟨τ,hτ,hτA,hbefore⟩ := exists_first_hit hvaluecont hinit hhit
    refine ⟨τ,⟨hτ.1.le,hτ.2⟩,fun _ => hτ.1,?_,hbefore,Or.inr hτA⟩
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt|rfl
    · exact (hbefore t ⟨ht.1,hlt⟩).le
    · exact hτA.le
  · have hstrict : ∀ t∈Icc 0 (T : ℝ), ‖(α t).1‖<(A : ℝ) := by
      push Not at hhit
      exact hhit
    exact ⟨T,⟨T.coe_nonneg,le_rfl⟩,fun h => h,
      fun t ht => (hstrict t ht).le,fun t ht => hstrict t ⟨ht.1,ht.2.le⟩,Or.inl rfl⟩

end WP.Analysis.PainleveCutoff
