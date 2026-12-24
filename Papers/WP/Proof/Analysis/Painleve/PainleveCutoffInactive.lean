import Papers.WP.Proof.Analysis.Painleve.PainleveStateBound
import Papers.WP.Proof.Analysis.Painleve.ContinuousFirstHit

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Metric
open scoped NNReal

/-- Truncation cannot act on a closed prefix where the actual solution value is
bounded: a first state-radius hit contradicts the exact PI energy estimate. -/
theorem cutoff_inactive_of_value_bound {α : ℝ → ℂ × ℂ} {A T : ℝ≥0} {z₀ d : ℂ}
    {w₀ : ℂ × ℂ} {τ : ℝ} (hτ : τ∈Icc 0 (T : ℝ)) (h₀ : α 0=w₀)
    (hcont : ContinuousOn α (Icc 0 τ))
    (hα : ∀ t∈Icc 0 τ, HasDerivWithinAt α
      (cutoffField (stateRadius A T z₀ d w₀) z₀ d t (α t)) (Icc 0 τ) t)
    (hvalue : ∀ t∈Icc 0 τ, ‖(α t).1‖≤A) :
    ∀ t∈Icc 0 τ, ‖α t‖<(stateRadius A T z₀ d w₀ : ℝ) := by
  have hinit : ‖α 0‖<(stateRadius A T z₀ d w₀ : ℝ) := by
    rw [h₀]
    exact initial_lt_stateRadius A T z₀ d w₀
  by_contra hnot
  push Not at hnot
  obtain ⟨σ,hσ,hσR,hbefore⟩ := exists_first_hit hcont.norm hinit hnot
  have hsub : Icc (0 : ℝ) σ ⊆ Icc 0 τ := Icc_subset_Icc le_rfl hσ.2
  have hinactive : ∀ t∈Icc 0 σ, ‖α t‖≤(stateRadius A T z₀ d w₀ : ℝ) := by
    intro t ht
    rcases lt_or_eq_of_le ht.2 with hlt|rfl
    · exact (hbefore t ⟨ht.1,hlt⟩).le
    · exact hσR.le
  have horiginal : ∀ t∈Icc 0 σ,
      HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc 0 σ) t := by
    intro t ht
    have h := (hα t (hsub ht)).mono hsub
    rwa [cutoffField_eq (hinactive t ht)] at h
  have hstrict := line_state_bound (A := A) (T := T) ⟨hσ.1.le,hσ.2.trans hτ.2⟩ h₀
    horiginal (fun t ht => hvalue t (hsub ht)) (show σ∈Icc 0 σ from ⟨hσ.1.le,le_rfl⟩)
  linarith

/-- The same bounded prefix satisfies the original PI state equation, including
both one-sided endpoints. -/
theorem original_ode_of_value_bound {α : ℝ → ℂ × ℂ} {A T : ℝ≥0} {z₀ d : ℂ}
    {w₀ : ℂ × ℂ} {τ : ℝ} (hτ : τ∈Icc 0 (T : ℝ)) (h₀ : α 0=w₀)
    (hcont : ContinuousOn α (Icc 0 τ))
    (hα : ∀ t∈Icc 0 τ, HasDerivWithinAt α
      (cutoffField (stateRadius A T z₀ d w₀) z₀ d t (α t)) (Icc 0 τ) t)
    (hvalue : ∀ t∈Icc 0 τ, ‖(α t).1‖≤A) :
    ∀ t∈Icc 0 τ, HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc 0 τ) t := by
  have hinactive := cutoff_inactive_of_value_bound hτ h₀ hcont hα hvalue
  intro t ht
  simpa only [cutoffField_eq (hinactive t ht).le] using hα t ht

end WP.Analysis.PainleveCutoff
