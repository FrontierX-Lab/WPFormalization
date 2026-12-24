import Papers.WP.Proof.Local.ConformalWitness.CovolumeWindows.AreaMonotonicity
import Papers.WP.Proof.Local.FullWindowSupport.Realizable
import Mathlib.GroupTheory.Finiteness

noncomputable section
open Set
open scoped UpperHalfPlane MatrixGroups

namespace WP.V5.Local.ConformalWitness.CovolumeWindows

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.WindowSupport WP.V5.Local.BallBorel

/-- Finite generation is detected by ONE actual COMPLETE displacement
window. Identity, powers and the original group relations are retained. -/
theorem fg_iff_full_window_generates (Gamma : SurfaceGroup) :
    Gamma.val.group.FG ↔
      ∃ N : ℕ, generatedGroup (actualFullWindow Gamma N) = Gamma.val.group := by
  constructor
  · rintro ⟨s, hs⟩
    have hbound : ∃ N : ℕ, ∀ a ∈ s, displacement a ≤ (N : ℝ) := by
      obtain ⟨B, hB⟩ := (s.finite_toSet.image displacement).bddAbove
      obtain ⟨N, hN⟩ := exists_nat_ge B
      exact ⟨N, fun a ha => (hB ⟨a, ha, rfl⟩).trans hN⟩
    obtain ⟨N, hN⟩ := hbound
    refine ⟨N, le_antisymm (generated_full_window_le Gamma N) ?_⟩
    rw [← hs]
    apply Subgroup.closure_mono
    intro a ha
    exact (mem_actualFullWindow Gamma N a).mpr
      ⟨by rw [← hs]; exact Subgroup.subset_closure ha, hN a ha⟩
  · rintro ⟨N, hN⟩
    exact hN ▸ (show (generatedGroup (actualFullWindow Gamma N)).FG from
      ⟨(actualFullWindow Gamma N).atoms, rfl⟩)

/-- The generatedSurface from that SAME window is literally the original
SurfaceGroup, not merely a homeomorphic or independently chosen group. -/
theorem fg_exists_generatedSurface_eq (Gamma : SurfaceGroup) (hfg : Gamma.val.group.FG) :
    ∃ (N : ℕ) (h : ValidGenerated (actualFullWindow Gamma N)),
      generatedSurface ⟨actualFullWindow Gamma N, h⟩ = Gamma := by
  obtain ⟨N, hN⟩ := fg_iff_full_window_generates Gamma |>.mp hfg
  refine ⟨N, actual_full_window_validGenerated Gamma N, ?_⟩
  apply Subtype.ext
  apply states_eq_of_groups_eq
  exact hN

end WP.V5.Local.ConformalWitness.CovolumeWindows
