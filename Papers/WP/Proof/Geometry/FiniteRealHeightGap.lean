import Mathlib.Basic.Real.Basic
import Mathlib.Data.Finset.Max
import Mathlib.Tactic.Linarith

noncomputable section
namespace WP.Geometry.HyperbolicDirichlet

/-- A finite set containing a positive height has an attained positive maximum
and an explicitly constructed positive gap below it, capped by half that maximum. -/
theorem finite_real_max_gap (s : Finset ℝ) (c : ℝ) (hc : c ∈ s) (hcpos : 0 < c) :
    ∃ M ∈ s, c ≤ M ∧ ∃ δ : ℝ, 0 < δ ∧ δ ≤ M / 2 ∧
      (∀ y ∈ s, y ≤ M) ∧ ∀ y ∈ s, y < M → y ≤ M - δ := by
  classical
  let M := s.max' ⟨c, hc⟩
  have hcM : c ≤ M := Finset.le_max' s c hc
  have hM : 0 < M := hcpos.trans_le hcM
  let gaps := insert (M / 2) ((s.filter (fun y => y < M)).image (fun y => M - y))
  have hne : gaps.Nonempty := Finset.insert_nonempty _ _
  let δ := gaps.min' hne
  have hδpos : 0 < δ := by
    have hm := Finset.min'_mem gaps hne
    change δ ∈ gaps at hm
    simp only [gaps, Finset.mem_insert, Finset.mem_image, Finset.mem_filter] at hm
    rcases hm with he | ⟨y, ⟨_, hy⟩, he⟩
    · rw [he]
      exact div_pos hM (by norm_num)
    · rw [← he]
      exact sub_pos.mpr hy
  refine ⟨M, Finset.max'_mem _ _, hcM, δ, hδpos,
    Finset.min'_le _ _ (Finset.mem_insert_self _ _), ?_, ?_⟩
  · exact fun y hy => Finset.le_max' s y hy
  · intro y hy hyM
    have hδ : δ ≤ M - y := Finset.min'_le _ _ (Finset.mem_insert_of_mem
      (Finset.mem_image.mpr ⟨y, Finset.mem_filter.mpr ⟨hy, hyM⟩, rfl⟩))
    linarith

end WP.Geometry.HyperbolicDirichlet
