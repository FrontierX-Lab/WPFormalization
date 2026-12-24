import Papers.WP.Proof.Analysis.Cohomology.ActualOpenAtlasDeRham
import Papers.WP.Proof.Analysis.Cohomology.ActualRealExteriorOverDimension

/-! The real de Rham groups of the actual open-chart complex vanish above
the real dimension of its model. -/

noncomputable section
set_option autoImplicit false

open CategoryTheory CategoryTheory.Limits

namespace WP.Geometry.Cohomology.OpenSmoothChartArrows

variable {ι A E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [Module.Finite ℝ E]
  (C : OpenSmoothChartArrows ι A E)

/-- Every actual arrow-compatible form above the chart dimension vanishes. -/
theorem forms_eq_zero_of_finrank_lt {n : ℕ} (h : Module.finrank ℝ E < n) (form : C.forms n) :
    form = 0 := by
  apply Subtype.ext
  funext i x
  exact realAlternatingForm_eq_zero_of_finrank_lt h (form.val i x)

/-- The genuine real cohomology group is zero in degrees above the model dimension. -/
theorem cohomology_isZero_of_finrank_lt {n : ℕ} (h : Module.finrank ℝ E < n) :
    IsZero (C.cohomology n) := by
  have hForms : Subsingleton (C.forms n) :=
    ⟨fun a b => (C.forms_eq_zero_of_finrank_lt h a).trans (C.forms_eq_zero_of_finrank_lt h b).symm⟩
  have hCenter : IsZero ((C.deRham.sc n).X₂) :=
    ModuleCat.isZero_of_iff_subsingleton.mpr hForms
  exact (C.deRham.sc n).isZero_homology_of_isZero_X₂ hCenter

end WP.Geometry.Cohomology.OpenSmoothChartArrows
