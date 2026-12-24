import Papers.WP.Proof.Analysis.Cohomology.CompactGlobalOne
import Papers.WP.Proof.Analysis.Cohomology.ComplexInversionTwoForm

/-! The reciprocal chart construction and its genuine exterior derivative. -/
set_option backward.isDefEq.respectTransparency false
noncomputable section
namespace WP.Geometry.ProjectiveH2Construction
open SmoothForms ProjectiveWedge ProjectiveDeRham ProjectiveNodal Filter Set
open scoped ContDiff Topology

 def swapAtlas (n : ℕ) : atlasForms n →ₗ[ℝ] atlasForms n where
  toFun w := ⟨fun i => w.val (!i), by
    intro i j z hz
    cases i <;> cases j
    · exact compatible w true true z hz
    · exact compatible w true false z hz
    · exact compatible w false true z hz
    · exact compatible w false false z hz⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl

 theorem swapAtlas_differential (n : ℕ) (w : atlasForms n) :
    atlasDifferential n (swapAtlas n w) = swapAtlas (n + 1) (atlasDifferential n w) := rfl

 theorem swapAtlas_involutive (n : ℕ) : Function.Involutive (swapAtlas n) := by
  intro w
  apply Subtype.ext
  funext i
  cases i <;> rfl

 theorem inverseOneForm_differential (a : smoothForms ℂ ℂ 1) (ha : HasCompactSupport a.val)
    (z : ℂ) (hz : z ≠ 0) :
    (differential ℂ ℂ 1 (inverseOneForm a ha)).val z =
      ((differential ℂ ℂ 1 a).val z⁻¹).compContinuousLinearMap
        (fderiv ℝ (fun x : ℂ => x⁻¹) z) := by
  have he : inverseOneValue a =ᶠ[𝓝 z] (fun x : ℂ =>
      (a.val x⁻¹).compContinuousLinearMap (fderiv ℝ (fun y : ℂ => y⁻¹) x)) := by
    filter_upwards [isOpen_ne.mem_nhds hz] with x hx
    rw [inverseOneValue_pullback, FubiniStudy.fderiv_complex_inverse x hx]
    rfl
  change extDeriv (inverseOneValue a) z = _
  rw [he.extDeriv_eq]
  exact extDeriv_pullback ((smooth ℂ ℂ a).differentiable (by simp)).differentiableAt
    (show ContDiffAt ℝ ∞ (fun x : ℂ => x⁻¹) z from contDiffAt_id.inv hz) (by simp)

 theorem inverseOneForm_differential_basis (a : smoothForms ℂ ℂ 1) (ha : HasCompactSupport a.val)
    (z : ℂ) (hz : z ≠ 0) :
    (differential ℂ ℂ 1 (inverseOneForm a ha)).val z ![1, Complex.I] =
      (‖z‖⁻¹ ^ 4 : ℝ) • ((differential ℂ ℂ 1 a).val z⁻¹ ![1, Complex.I]) := by
  rw [inverseOneForm_differential a ha z hz]
  exact ComplexInversion.twoForm_actual_inverse_comp _ z hz

end WP.Geometry.ProjectiveH2Construction
