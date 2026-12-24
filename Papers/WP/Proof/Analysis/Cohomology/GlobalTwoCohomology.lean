import Papers.WP.Proof.Analysis.Cohomology.GlobalTensors
import Papers.WP.Proof.Analysis.Cohomology.FubiniStudyChartCohomology

/-! Genuine degree-two de Rham quotient on the same projective line, represented
by its actual atlas-compatible smooth forms. The frozen actual global curvature
defines a class in this quotient. Its nonvanishing and integral pairing still
require a global Stokes theorem; they are not assumptions of this construction. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveDeRham
open ProjectiveNodal SmoothForms FubiniStudy

theorem atlas_two_form_closed (w : atlasForms 2) : atlasDifferential 2 w = 0 := by
  apply Subtype.ext
  funext i
  exact plane_two_form_closed (w.val i)

/-- Genuine exact global two-forms, with actual global one-form primitives. -/
def exactTwoForms : Submodule ℝ (atlasForms 2) := (atlasDifferential 1).range

/-- Since all global two-forms are closed, this is exactly degree-two de Rham
cohomology of the represented actual atlas. -/
abbrev ProjectiveH2 := atlasForms 2 ⧸ exactTwoForms

def twoClass : atlasForms 2 →ₗ[ℝ] ProjectiveH2 := exactTwoForms.mkQ

theorem twoClass_eq_iff (w v : atlasForms 2) :
    twoClass w = twoClass v ↔ ∃ a : atlasForms 1, atlasDifferential 1 a = w - v :=
  Submodule.Quotient.eq _

theorem twoClass_eq_zero_iff (w : atlasForms 2) :
    twoClass w = 0 ↔ ∃ a : atlasForms 1, atlasDifferential 1 a = w :=
  Submodule.Quotient.mk_eq_zero _

/-- The actual Fubini--Study curvature satisfies the global gluing equations. -/
def curvatureAtlas : atlasForms 2 := by
  refine ⟨fun _ => smoothCurvature, ?_⟩
  intro i j z hz
  by_cases hij : i = j
  · subst j
    change extDeriv connectionForm z =
      (extDeriv connectionForm (lineTransition i i z)).compContinuousLinearMap
        (fderiv ℝ (lineTransition i i) z)
    have ht : lineTransition i i = id := by funext x; simp [lineTransition]
    rw [ht, fderiv_id]
    change extDeriv connectionForm z =
      (extDeriv connectionForm z).compContinuousLinearMap (ContinuousLinearMap.id ℝ ℂ)
    rfl
  · have hz0 : z ≠ 0 := by simpa only [lineOverlap, hij, ↓reduceIte, Set.mem_ofPred_eq] using hz
    change extDeriv connectionForm z =
      (extDeriv connectionForm (lineTransition i j z)).compContinuousLinearMap
        (fderiv ℝ (lineTransition i j) z)
    have ht : lineTransition i j = (fun x : ℂ => x⁻¹) := by funext x; simp [lineTransition, hij]
    rw [ht, fderiv_complex_inverse z hz0]
    apply ContinuousAlternatingMap.ext
    intro v
    have hv : (fun k => ((-(z ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℂ) (v k)) =
        (fun k => -v k / z ^ 2) := by
      funext k
      simp only [_root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
      ring
    change extDeriv connectionForm z v = extDeriv connectionForm z⁻¹
      (fun k => ((-(z ^ 2)⁻¹) • ContinuousLinearMap.id ℝ ℂ) (v k))
    rw [hv]
    exact (local_curvature_inverse z hz0 v).symm

/-- The constructed global representative is exactly the frozen intrinsic
global curvature of the actual dual tautological connection. -/
theorem curvatureAtlas_globalTensor (p : PLine) :
    globalTensor curvatureAtlas p = hyperplaneGlobalCurvature p := rfl

/-- Its actual de Rham class. No integral or nonvanishing is specified by fiat. -/
def curvatureClass : ProjectiveH2 := twoClass curvatureAtlas

theorem curvatureClass_zero_iff_global_primitive :
    curvatureClass = 0 ↔ ∃ a : atlasForms 1, atlasDifferential 1 a = curvatureAtlas :=
  twoClass_eq_zero_iff curvatureAtlas

/-- The two local connection forms fail to glue as an ordinary global 1-form;
they cannot be used as a global primitive of the curvature. -/
theorem local_connection_not_compatible :
    (fun _ : Bool => smoothConnection) ∉ atlasForms 1 := by
  intro h
  have hh := h false true (1 : ℂ) (by simp [lineOverlap])
  have he := congrArg (fun a : ℂ [⋀^Fin 1]→L[ℝ] ℂ => a (fun _ => 1)) hh
  change connectionForm 1 (fun _ => 1) =
    (connectionForm (lineTransition false true 1)).compContinuousLinearMap
      (fderiv ℝ (lineTransition false true) 1) (fun _ => 1) at he
  simp only [lineTransition, Bool.false_eq_true, ↓reduceIte, inv_one] at he
  change connectionForm 1 (fun _ => 1) =
    (connectionForm 1).compContinuousLinearMap
      (fderiv ℝ (fun z : ℂ => z⁻¹) 1) (fun _ => 1) at he
  rw [fderiv_complex_inverse 1 one_ne_zero] at he
  norm_num [connectionForm_apply, connectionCoeff,
    ContinuousAlternatingMap.compContinuousLinearMap_apply] at he

end WP.Geometry.ProjectiveDeRham
