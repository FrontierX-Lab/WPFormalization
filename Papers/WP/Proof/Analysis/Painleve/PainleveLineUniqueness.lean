import Papers.WP.Proof.Analysis.Painleve.PainleveCutoffField
import Mathlib.Analysis.Normed.Group.Bounded

noncomputable section
namespace WP.Analysis.PainleveCutoff
open Set Metric
open scoped NNReal

/-- Uniqueness for actual cutoff trajectories on a closed interval, with the
initial time allowed at either endpoint. -/
theorem cutoff_solution_unique_on_Icc {R : ℝ≥0} {z₀ d : ℂ} {a b c : ℝ}
    {α β : ℝ → ℂ × ℂ} (hc : c∈Icc a b)
    (hα : ∀ t∈Icc a b, HasDerivWithinAt α (cutoffField R z₀ d t (α t)) (Icc a b) t)
    (hβ : ∀ t∈Icc a b, HasDerivWithinAt β (cutoffField R z₀ d t (β t)) (Icc a b) t)
    (heq : α c=β c) : EqOn α β (Icc a b) := by
  have hαcont : ContinuousOn α (Icc a b) := fun t ht => (hα t ht).continuousWithinAt
  have hβcont : ContinuousOn β (Icc a b) := fun t ht => (hβ t ht).continuousWithinAt
  intro t ht
  rcases le_total c t with hct|htc
  · have hsub : Icc c t ⊆ Icc a b := Icc_subset_Icc hc.1 ht.2
    have h := ODE_solution_unique
      (fun s => cutoffField_lipschitz R z₀ d s) (hαcont.mono hsub)
      (fun s hs => (hα s (hsub ⟨hs.1,hs.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hc.1.trans hs.1,hs.2.trans_le ht.2⟩))
      (hβcont.mono hsub)
      (fun s hs => (hβ s (hsub ⟨hs.1,hs.2.le⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsGE_of_mem ⟨hc.1.trans hs.1,hs.2.trans_le ht.2⟩)) heq
    exact h ⟨hct,le_rfl⟩
  · have hsub : Icc t c ⊆ Icc a b := Icc_subset_Icc ht.1 hc.2
    have h := ODE_solution_unique_of_mem_Icc_left
      (s := fun _ => Set.univ) (fun s _ => (cutoffField_lipschitz R z₀ d s).lipschitzOnWith)
      (hαcont.mono hsub)
      (fun s hs => (hα s (hsub ⟨hs.1.le,hs.2⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1.trans_lt hs.1,hs.2.trans hc.2⟩))
      (fun _ _ => mem_univ _) (hβcont.mono hsub)
      (fun s hs => (hβ s (hsub ⟨hs.1.le,hs.2⟩)).mono_of_mem_nhdsWithin
        (Icc_mem_nhdsLE_of_mem ⟨ht.1.trans_lt hs.1,hs.2.trans hc.2⟩))
      (fun _ _ => mem_univ _) heq
    exact h ⟨le_rfl,htc⟩

/-- The original PI state equation has a unique actual solution on every common
closed real interval. Compactness supplies the cutoff bound; it is not a new
boundedness hypothesis on the solutions. -/
theorem line_solution_unique_on_Icc {z₀ d : ℂ} {a b c : ℝ}
    {α β : ℝ → ℂ × ℂ} (hc : c∈Icc a b)
    (hα : ∀ t∈Icc a b, HasDerivWithinAt α (lineField z₀ d t (α t)) (Icc a b) t)
    (hβ : ∀ t∈Icc a b, HasDerivWithinAt β (lineField z₀ d t (β t)) (Icc a b) t)
    (heq : α c=β c) : EqOn α β (Icc a b) := by
  have hαcont : ContinuousOn α (Icc a b) := fun t ht => (hα t ht).continuousWithinAt
  have hβcont : ContinuousOn β (Icc a b) := fun t ht => (hβ t ht).continuousWithinAt
  have hcompact := (isCompact_Icc.image_of_continuousOn hαcont).union
    (isCompact_Icc.image_of_continuousOn hβcont)
  obtain ⟨R,hR,hbound⟩ := hcompact.isBounded.exists_pos_norm_le
  let Rn : ℝ≥0 := ⟨R,hR.le⟩
  apply cutoff_solution_unique_on_Icc (R := Rn) (z₀ := z₀) (d := d) hc _ _ heq
  · intro t ht
    have hbnd : ‖α t‖≤(Rn : ℝ) := hbound _ (Or.inl ⟨t,ht,rfl⟩)
    simpa only [cutoffField_eq hbnd] using hα t ht
  · intro t ht
    have hbnd : ‖β t‖≤(Rn : ℝ) := hbound _ (Or.inr ⟨t,ht,rfl⟩)
    simpa only [cutoffField_eq hbnd] using hβ t ht

end WP.Analysis.PainleveCutoff
