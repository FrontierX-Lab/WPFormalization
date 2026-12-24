import Papers.WP.Proof.Analysis.Cohomology.CompactInverseOne
import Papers.WP.Proof.Analysis.Cohomology.AtlasForms

/-! Genuine global extension of a compactly supported plane one-form. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open SmoothForms ProjectiveWedge ProjectiveDeRham ProjectiveNodal ContinuousAlternatingMap

 theorem inverseDerivative_inverse (z v : ℂ) (hz : z ≠ 0) :
    inverseDerivative z⁻¹ (inverseDerivative z v) = v := by
  simp only [inverseDerivative, _root_.smul_apply, ContinuousLinearMap.id_apply, smul_eq_mul]
  field_simp

 theorem inverseOneValue_inverse_pullback (a : smoothForms ℂ ℂ 1) (z : ℂ) (hz : z ≠ 0) :
    (inverseOneValue a z⁻¹).compContinuousLinearMap (inverseDerivative z) = a.val z := by
  rw [inverseOneValue_pullback, inv_inv]
  apply ContinuousAlternatingMap.ext
  intro v
  change a.val z (fun k => inverseDerivative z⁻¹ (inverseDerivative z (v k))) = a.val z v
  simp only [inverseDerivative_inverse z _ hz]

/-- The finite chart is exactly the original compactly supported form; the
infinity chart is the genuine inversion pullback, smoothly extended at zero. -/
 def compactGlobalOne (a : smoothForms ℂ ℂ 1) (ha : HasCompactSupport a.val) : atlasForms 1 := by
  refine ⟨(fun i : Bool => if i then inverseOneForm a ha else a), ?_⟩
  intro i j z hz
  cases i <;> cases j
  · have ht : lineTransition false false = id := rfl
    simp only [Bool.false_eq_true, ↓reduceIte, transitionPullback, ht, fderiv_id]
    rfl
  · have hz0 : z ≠ 0 := hz
    change a.val z = (inverseOneValue a z⁻¹).compContinuousLinearMap
      (fderiv ℝ (fun x : ℂ => x⁻¹) z)
    rw [FubiniStudy.fderiv_complex_inverse z hz0]
    exact (inverseOneValue_inverse_pullback a z hz0).symm
  · have hz0 : z ≠ 0 := hz
    change inverseOneValue a z = (a.val z⁻¹).compContinuousLinearMap
      (fderiv ℝ (fun x : ℂ => x⁻¹) z)
    rw [FubiniStudy.fderiv_complex_inverse z hz0]
    exact inverseOneValue_pullback a z
  · have ht : lineTransition true true = id := rfl
    simp only [↓reduceIte, transitionPullback, ht, fderiv_id]
    rfl

@[simp] theorem compactGlobalOne_finite (a : smoothForms ℂ ℂ 1) (ha : HasCompactSupport a.val) :
    (compactGlobalOne a ha).val false = a := rfl

@[simp] theorem compactGlobalOne_infinity (a : smoothForms ℂ ℂ 1) (ha : HasCompactSupport a.val) :
    (compactGlobalOne a ha).val true = inverseOneForm a ha := rfl

 theorem compactGlobalOne_differential_finite (a : smoothForms ℂ ℂ 1) (ha : HasCompactSupport a.val) :
    (atlasDifferential 1 (compactGlobalOne a ha)).val false = differential ℂ ℂ 1 a := rfl

end WP.Geometry.ProjectiveH2Construction
