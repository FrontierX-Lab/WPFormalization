import Papers.WP.Proof.Analysis.Cohomology.RealComplexComparison
import Papers.WP.Proof.Analysis.Cohomology.CupPairing

/-! The actual normalized O(1) curvature is a real-valued global two-form.
Its class belongs to the actual real even de Rham ring. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveRealCohomology
open ProjectiveDeRham ProjectiveWedge ProjectiveStokes FubiniStudy MeasureTheory

 def normalizedCurvatureForm : atlasForms 2 :=
  scalarProduct (constantFunction (Complex.I / (2 * Real.pi))) curvatureAtlas

 theorem normalizedCurvatureForm_basis (i : Bool) (z : ℂ) :
    ((normalizedCurvatureForm.val i).val z) ![1, Complex.I] = (fsDensity z : ℂ) :=
  normalized_curvature_density z

/-- Reality is proved for the actual tensor, by its full real basis. -/
 theorem normalizedCurvatureForm_real : conjugateForm 2 normalizedCurvatureForm = normalizedCurvatureForm := by
  apply Subtype.ext
  funext i
  apply Subtype.ext
  funext z
  apply twoForm_ext_basis
  rw [conjugateForm_apply, normalizedCurvatureForm_basis]
  exact Complex.conj_ofReal _

/-- Exact intrinsic tensor identification with the already constructed actual
O(1) global connection curvature, with the standard Chern normalization. -/
 theorem normalizedCurvatureForm_globalTensor (p : ProjectiveNodal.PLine) :
    globalTensor normalizedCurvatureForm p =
      (Complex.I / (2 * Real.pi)) • hyperplaneGlobalCurvature p := by
  apply ContinuousAlternatingMap.ext
  intro v
  rfl

 theorem normalizedCurvatureForm_actual_integral : projectiveIntegral normalizedCurvatureForm = 1 := by
  rw [projectiveIntegral_eq_finite_chart]
  change (∫ z : ℂ, ((normalizedCurvatureForm.val false).val z) ![1, Complex.I]) = 1
  simp_rw [normalizedCurvatureForm_basis]
  rw [integral_complex_ofReal, integral_fsDensity, Complex.ofReal_one]

 def realCurvatureCycle : realProjectiveDGA.evenCycles :=
  ⟨⟨(0, 0, normalizedCurvatureForm), by
    change (conjugateForm 0 0, conjugateForm 1 0, conjugateForm 2 normalizedCurvatureForm) =
      (0, 0, normalizedCurvatureForm)
    rw [map_zero, map_zero, normalizedCurvatureForm_real]⟩, by
    constructor
    · apply Subtype.ext
      change (0, atlasDifferential 0 0, atlasDifferential 1 0) = (0, 0, 0)
      simp only [map_zero]
    · apply Subtype.ext
      change (0, -(0 : atlasForms 1), normalizedCurvatureForm) = (0, 0, normalizedCurvatureForm)
      rw [neg_zero]⟩

/-- The de Rham class of `iF/(2π)`; no topological Chern comparison is assumed. -/
 def realCurvatureClass : RealProjectiveEvenCohomology := realProjectiveDGA.evenClassMap realCurvatureCycle

 theorem realCurvatureClass_complexification :
    realToComplexEven realCurvatureClass = evenTwoClass normalizedCurvatureForm := rfl

end WP.Geometry.ProjectiveRealCohomology
