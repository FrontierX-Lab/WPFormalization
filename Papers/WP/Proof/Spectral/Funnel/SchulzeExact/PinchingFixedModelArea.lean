import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingAreaMeasure
import Papers.WP.Proof.Spectral.Funnel.SchulzeExact.PinchingCyclicFermiArea

/-! The full positive cyclic models have the same area realization on a
fixed, signed, period-one cylinder cell. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped MatrixGroups UpperHalfPlane ENNReal

namespace WP.V5.Spectral.SchulzeExact

open WP.V5.Stage1.FermiCollar WP.Geometry.HyperbolicModel
open WP.Geometry.HyperbolicModel.Axial WP.Geometry.HyperbolicModel.Axial.Classification

def pinchingAreaHomeomorph (ell : ℝ) (h : ell ≠ 0) : (ℝ × ℝ) ≃ₜ (ℝ × ℝ) where
  toFun p := (ell * Real.sinh p.1,p.2)
  invFun p := (Real.arsinh (p.1 / ell),p.2)
  left_inv p := by
    apply Prod.ext
    · change Real.arsinh ((ell * Real.sinh p.1) / ell) = p.1
      rw [mul_div_cancel_left₀ _ h,Real.arsinh_sinh]
    · rfl
  right_inv p := by
    apply Prod.ext
    · change ell * Real.sinh (Real.arsinh (p.1 / ell)) = p.1
      rw [Real.sinh_arsinh,mul_div_cancel₀ _ h]
    · rfl
  continuous_toFun :=
    ((Real.continuous_sinh.comp continuous_fst).const_mul ell).prodMk continuous_snd
  continuous_invFun :=
    (Real.continuous_arsinh.comp (continuous_fst.div_const ell)).prodMk continuous_snd

/-- The signed area coordinate changes the physical period cell of every
positive cyclic model to the same restricted Lebesgue measure. -/
theorem physical_cyclic_fermi_area_to_fixed (ell : ℝ) (hell : 0 < ell) :
    MeasurePreserving (pinchingAreaHomeomorph ell hell.ne')
      ((physicalFermiArea ell).restrict cyclicFullFermiCell)
      ((volume : Measure (ℝ × ℝ)).restrict cyclicFullFermiCell) := by
  let radial : ℝ → ℝ≥0∞ := fun r => ENNReal.ofReal (ell * Real.cosh r)
  let mu := (volume : Measure ℝ).withDensity radial
  let nu := (volume : Measure ℝ).restrict (Ico (0 : ℝ) 1)
  have hRadial : Measurable radial :=
    ENNReal.measurable_ofReal.comp ((Real.continuous_cosh.const_mul ell).measurable)
  have hProd : physicalFermiArea ell = mu.prod (volume : Measure ℝ) :=
    (prod_withDensity_left hRadial).symm
  have hSource : (physicalFermiArea ell).restrict cyclicFullFermiCell = mu.prod nu := by
    unfold cyclicFullFermiCell
    rw [hProd,← Measure.prod_restrict,Measure.restrict_univ]
  have hTarget : ((volume : Measure (ℝ × ℝ)).restrict cyclicFullFermiCell) =
      (volume : Measure ℝ).prod nu := by
    change ((volume : Measure ℝ).prod (volume : Measure ℝ)).restrict
      (univ ×ˢ Ico (0 : ℝ) 1) = _
    rw [← Measure.prod_restrict,Measure.restrict_univ]
  rw [hSource,hTarget]
  exact (positive_pinching_radial_measure_preserving ell hell).prod (MeasurePreserving.id nu)

/-- A fixed signed area coordinate gives the actual Hilbert measure of
the positive geometric cyclic model, with the original quotient and no
parameter-dependent density. -/
theorem actual_cyclic_fixed_model_area (A : SL(2, ℝ))
    (hA : 2 < |Matrix.trace A.val|)
    [DiscreteTopology (Subgroup.zpowers A)] [IsCancelSMul (Subgroup.zpowers A) ℍ] :
    let ell := translationLength A
    let h := (translationLength_pos A hA).ne'
    let q := OrbitSurface.projection (Subgroup.zpowers A) ∘ (axialFermiChart A hA).symm
    let rho := q ∘ (pinchingAreaHomeomorph ell h).symm
    MeasurePreserving rho ((volume : Measure (ℝ × ℝ)).restrict cyclicFullFermiCell)
      (OrbitSurface.area (Subgroup.zpowers A)) := by
  let ell := translationLength A
  have h := translationLength_pos A hA
  let E := (pinchingAreaHomeomorph ell h.ne').toMeasurableEquiv
  have hE : MeasurePreserving E ((physicalFermiArea ell).restrict cyclicFullFermiCell)
      ((volume : Measure (ℝ × ℝ)).restrict cyclicFullFermiCell) :=
    physical_cyclic_fermi_area_to_fixed ell h
  have hQ := (actual_cyclic_full_fermi_cell A hA).2.2
  exact hQ.comp (MeasurePreserving.symm E hE)

end WP.V5.Spectral.SchulzeExact
