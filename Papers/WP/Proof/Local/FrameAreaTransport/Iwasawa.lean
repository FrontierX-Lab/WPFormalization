import Papers.WP.Proof.Local.TupleIntegral.FrameHaarCoordinates
import Mathlib.MeasureTheory.Integral.Lebesgue.Map
import Mathlib.MeasureTheory.Measure.Prod

noncomputable section
set_option autoImplicit false
open Set MeasureTheory
open scoped ENNReal UpperHalfPlane MatrixGroups
namespace WP.V5.Local.FrameArea
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.TupleIntegral

/-- Literal Iwasawa restriction formula at the ORIGINAL Dirichlet frame set.
The angle law has mass one; no finite-covolume hypothesis is present. -/
theorem frame_dirichlet_lintegral (Γ : SurfaceGroup) (f : PSL2 → ℝ≥0∞)
    (hf : Measurable f) :
    (∫⁻ g in frameFundamentalSet Γ, f g ∂modelFrameHaar) =
      ∫⁻ z in dirichletDomain Γ, ∫⁻ θ, f (modelFrame (z,θ)) ∂rotationAngleLaw ∂volume := by
  let := rotationAngleLaw_isProbability
  have he : modelFrame ⁻¹' frameFundamentalSet Γ = dirichletDomain Γ ×ˢ univ := by
    ext p
    change (modelFrame p • UpperHalfPlane.I ∈ dirichletDomain Γ) ↔
      (p.1 ∈ dirichletDomain Γ ∧ p.2 ∈ (univ : Set ℝ))
    simp only [modelFrame_smul_I,mem_univ,and_true]
  rw [modelFrameHaar,Measure.restrict_map continuous_modelFrame.measurable
    (measurableSet_frameFundamentalSet Γ),he,←Measure.restrict_prod_eq_prod_univ,
    lintegral_map hf continuous_modelFrame.measurable]
  exact lintegral_prod _ ((hf.comp continuous_modelFrame.measurable).aemeasurable)

/-- Tests depending only on the actual root integrate against physical area,
not a fixed-frame pushforward or a normalized probability measure. -/
theorem frame_root_lintegral (Γ : SurfaceGroup) (f : ℍ → ℝ≥0∞) (hf : Measurable f) :
    (∫⁻ g in frameFundamentalSet Γ, f (g • UpperHalfPlane.I) ∂modelFrameHaar) =
      ∫⁻ z in dirichletDomain Γ, f z ∂volume := by
  let := rotationAngleLaw_isProbability
  have hm : Measurable (fun g : PSL2 => f (g • UpperHalfPlane.I)) :=
    hf.comp ((continuous_id : Continuous (fun g : PSL2 => g)).smul continuous_const).measurable
  rw [frame_dirichlet_lintegral Γ (fun g : PSL2 => f (g • UpperHalfPlane.I)) hm]
  simp only [modelFrame_smul_I,lintegral_const,measure_univ,mul_one]

end WP.V5.Local.FrameArea
