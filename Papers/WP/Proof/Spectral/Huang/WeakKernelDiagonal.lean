import Papers.WP.Proof.Spectral.Huang.WeakKernelConstant
import Papers.WP.Proof.Spectral.Huang.WeakKernelLower
import Papers.WP.Proof.Spectral.Cusps.ActualCuspAtlasNoncompact

/-! The constant contribution on every actual positive-cusp atlas. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false

open MeasureTheory Set Polynomial
open scoped CStarAlgebra InnerProductSpace MatrixGroups UpperHalfPlane ENNReal
open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.V5.Spectral WP.V5.Spectral.ActualMeanCorrection WP.V5.Spectral.HuangContinuous
open WP.V5.Task2.CriticalMoving WP.V5.Task2.CriticalMoving.PartialSpectral

namespace WP.V5.AmbientSpectral
variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free

theorem weak_abel_diagonal_lower (hn : 1 ≤ n)
    (hf : ActualPDE.surfaceArea C.lift.group univ ≠ ⊤)
    (b : HuangBump) (p : Polynomial ℝ)
    (hp : ∀ x ∈ Icc 0 (huangMultiplierA b), 0 ≤ (Polynomial.X * p).eval x)
    (q : ActualPDE.Surface C.lift.group) :
    (Polynomial.X * p).eval (huangMultiplierA b) /
        (ActualPDE.surfaceArea C.lift.group).real univ ≤
      orbitAbelKernel C.lift.group (huangPolynomialTest b (Polynomial.X * p)) q q := by
  let μ := ActualPDE.surfaceArea C.lift.group
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr hf⟩
  let : μ.IsOpenPosMeasure := ActualOperator.actual_surfaceArea_isOpenPosMeasure C.lift.group
  have hCount : C.atlas.count = n := by
    simpa only [Fintype.card_fin] using (Fintype.card_congr C.labels).symm
  have hNC : ¬ IsCompact (univ : Set (ActualPDE.Surface C.lift.group)) :=
    Cusps.actual_noncompact_of_positive_cusp_atlas C.lift.group C.atlas (by omega)
  obtain ⟨T, hT, hSmooth, hEven, hSupp, _⟩ := huangBruin_radial_multiplier_data b p
  exact weak_kernel_lower μ _ (continuous_orbitAbelKernel C.lift.group _
    hSmooth hEven T hT hSupp) _ (native_abel_constant_lower Γ C.lift
      (ActualOperator.closedDifferentialGraph_singleValued C.lift.group) hNC b p hp) q

end WP.V5.AmbientSpectral
