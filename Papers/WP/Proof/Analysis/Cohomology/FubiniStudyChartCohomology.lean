import Papers.WP.Proof.Analysis.Cohomology.PlaneForms
import Papers.WP.Proof.Geometry.FubiniStudyCurvature

/-! The already constructed Fubini--Study connection and curvature as actual
smooth forms and additive cohomology classes on the finite chart `ℂ`.

The curvature is exact on this chart and hence has zero chart cohomology class.
This makes no assertion of global exactness on `PLine`; in particular it is not
an assertion that the global Chern class or normalized curvature integral is zero.
-/
noncomputable section
namespace WP.Geometry.FubiniStudy
open SmoothForms

/-- The actual frozen local connection, as a bundled smooth form. -/
def smoothConnection : smoothForms ℂ ℂ 1 := ⟨connectionForm, connectionForm_contDiff⟩

/-- The actual curvature, obtained using Mathlib's exterior derivative. -/
def smoothCurvature : smoothForms ℂ ℂ 2 := differential ℂ ℂ 1 smoothConnection

@[simp] theorem smoothCurvature_value (z : ℂ) :
    smoothCurvature.val z = extDeriv connectionForm z := rfl

theorem smoothCurvature_closed : differential ℂ ℂ 2 smoothCurvature = 0 :=
  differential_squared ℂ ℂ 1 smoothConnection

/-- Exactness is proved using the actual connection form as the primitive. -/
theorem smoothCurvature_class_zero : planeTwoClass smoothCurvature = 0 :=
  (classMap_eq_zero_iff ℂ ℂ 1 _).mpr ⟨smoothConnection, rfl⟩

/-- The resulting closed representative is the previous concrete curvature. -/
theorem smoothCurvature_normalized_value (z : ℂ) :
    Complex.I / (2 * Real.pi) * smoothCurvature.val z ![1, Complex.I] =
      (fsDensity z : ℂ) := normalized_curvature_density z

/-- Local exactness coexists with the genuine noncompact-chart integral `1`.
No compact global Stokes or Chern identification is used. -/
theorem smoothCurvature_normalized_integral :
    (∫ z : ℂ, (Complex.I / (2 * Real.pi) *
      smoothCurvature.val z ![1, Complex.I]).re) = 1 := integral_normalized_curvature

end WP.Geometry.FubiniStudy
