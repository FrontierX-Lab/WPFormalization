import Papers.WP.Proof.Local.WindowConjugation.Displacement
import Papers.WP.Proof.Local.FullWindowProjective.BallComparison

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 600000
open Set MeasureTheory
open scoped Classical
namespace WP.V5.Local.WindowConjugation
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral WP.V5.Local.Factorial
open WP.V5.Local.WindowGroup WP.V5.Local.WindowSupport WP.V5.Local.BallBorel
open WP.V5.Local.SurfaceRooting

/-- A literal Borel finite-window decoder. Outside the already proved good
locus it is the explicit empty configuration, never a probability-law fallback. -/
def conjugatedFullDecoder (h : PSL2) (N : ℕ) (q : Configuration PSL2) : Configuration PSL2 :=
  if hq : ValidGenerated q then
    actualFullWindow (reframedSurface (generatedSurface ⟨q,hq⟩) h) N else emptyConfiguration

theorem measurable_conjugatedFullDecoder (h : PSL2) (N : ℕ) :
    Measurable (conjugatedFullDecoder h N) := by
  let := WP.V5.Local.BallBorel.ClassicalTopology.secondCountableSubgroupState
  have hg : Measurable (fun q : GoodConfiguration =>
      actualFullWindow (reframedSurface (generatedSurface q) h) N) :=
    (measurable_actual_full_window N).comp
      (measurable_reframedSurface.comp (measurable_generatedSurface.prodMk measurable_const))
  exact hg.dite measurable_const measurableSet_goodConfiguration

/-- Exact SAME actual conjugated window, with the original enlargement
N+2*d(I,hI)<=M. All powers and identity remain present; no whole-group equality
between the finite generated subgroup and Γ is asserted. -/
theorem conjugatedFullDecoder_actual (Γ : SurfaceGroup) (h : PSL2) (M N : ℕ)
    (hMN : (N : ℝ)+2*displacement h ≤ (M : ℝ)) :
    conjugatedFullDecoder h N (actualFullWindow Γ M)=actualFullWindow (reframedSurface Γ h) N := by
  let q := actualFullWindow Γ M
  have hq : ValidGenerated q := actual_full_window_validGenerated Γ M
  rw [conjugatedFullDecoder,dite_eq_left hq]
  have hle : generatedGroup q ≤ Γ.val.group := generated_full_window_le Γ M
  have he : (actualFullWindow (reframedSurface (generatedSurface ⟨q,hq⟩) h) N).atoms=
      (actualFullWindow (reframedSurface Γ h) N).atoms := by
    apply Finset.ext
    intro a
    rw [mem_actualFullWindow,mem_actualFullWindow,mem_reframedSurface,mem_reframedSurface]
    change (h*a*h⁻¹ ∈ generatedGroup q ∧ displacement a ≤ (N : ℝ)) ↔
      (h*a*h⁻¹ ∈ Γ.val.group ∧ displacement a ≤ (N : ℝ))
    constructor
    · rintro ⟨ha,hd⟩
      exact ⟨hle ha,hd⟩
    · rintro ⟨ha,hd⟩
      refine ⟨Subgroup.subset_closure ?_,hd⟩
      exact (mem_actualFullWindow Γ M (h*a*h⁻¹)).mpr ⟨ha,
        (displacement_conjugate_le h a).trans (by linarith)⟩
  exact congrArg Configuration.mk he
end WP.V5.Local.WindowConjugation
