import Papers.WP.Proof.Analysis.Cohomology.AtlasForms

/-! Any actual global smooth form is determined by its finite chart. The value
at the infinity origin follows from genuine continuity and density. -/
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open SmoothForms ProjectiveDeRham Set

 theorem atlas_finite_injective (n : ℕ) :
    Function.Injective (fun a : atlasForms n => a.val false) := by
  intro a b hab
  change a.val false = b.val false at hab
  apply Subtype.ext
  funext i
  cases i
  · exact hab
  · apply Subtype.ext
    apply Continuous.ext_on (dense_compl_singleton (0 : ℂ))
      (smooth ℂ ℂ (a.val true)).continuous (smooth ℂ ℂ (b.val true)).continuous
    intro z hz
    calc
      (a.val true).val z = transitionPullback n true false (a.val false).val z := compatible a true false z hz
      _ = transitionPullback n true false (b.val false).val z := by rw [hab]
      _ = (b.val true).val z := (compatible b true false z hz).symm

end WP.Geometry.ProjectiveH2Construction
