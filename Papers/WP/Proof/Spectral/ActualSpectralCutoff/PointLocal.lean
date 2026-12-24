import Papers.WP.Proof.Spectral.ActualSpectralCutoff.Identity
import Papers.WP.Proof.Probability.V5RadonVague
import Mathlib.MeasureTheory.Integral.CompactlySupported

/-! OWN local finiteness of the SAME full actual point spectral measure.
No count field, eigenvalue enumeration, discarded zero or spectral decoder. -/
noncomputable section
set_option autoImplicit false
open scoped MatrixGroups UpperHalfPlane Topology
namespace WP.V5.Stage1.RegularizedHeat.SpectralCutoff
open Set MeasureTheory WP.Geometry.HyperbolicModel WP.V5.Task2.CriticalMoving
open WP.V5.Stage1.RegularizedHeat.SourceProposal
open WP.V5.Stage1.RegularizedHeat.Classical

/-- A single true positive heat moment controls all lower energy intervals.
The actual source application below discharges this L1 premise from the
approved classical formula; no paper count result is a hypothesis. -/
theorem lower_interval_finite_of_exp_integrable (mu : Measure ℝ)
    (hw : Integrable (fun x : ℝ=>Real.exp (-x)) mu) (a : ℝ) : mu (Iio a)<⊤ := by
  have hi : Integrable ((Iio a).indicator (fun _ : ℝ=>(1:ℝ))) mu := by
    apply (hw.const_mul (Real.exp a)).mono'
      (measurable_const.indicator measurableSet_Iio).aestronglyMeasurable
    filter_upwards [] with x
    by_cases hx:x∈Iio a
    · rw [indicator_of_mem hx]
      simp only [norm_one]
      rw [←Real.exp_add]
      exact Real.one_le_exp (by have hx0:x<a:=hx;linarith)
    · rw [indicator_of_notMem hx]
      simp only [norm_zero]
      positivity
  have hOn : IntegrableOn (fun _ : ℝ=>(1:ℝ)) (Iio a) mu :=
    (integrable_indicator_iff measurableSet_Iio).mp hi
  exact ((integrableOn_const_iff).mp hOn).resolve_left (by simp)

theorem locallyFinite_of_exp_integrable (mu : Measure ℝ)
    (hw : Integrable (fun x : ℝ=>Real.exp (-x)) mu) : IsLocallyFiniteMeasure mu := by
  refine ⟨fun x=>⟨Iio (x+1),Iio_mem_nhds (by linarith),?_⟩⟩
  exact lower_interval_finite_of_exp_integrable mu hw (x+1)

/-- Includes every actual L2 point mode, zero and embedded multiplicity.
There is no positivity-of-spectrum premise and no truncation to NNReal. -/
theorem actual_point_locallyFinite
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    IsLocallyFiniteMeasure
      (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) := by
  have hh:=((actual_selberg_heat Γ C E hG) hE hf 1 (by norm_num)).1
  have he : Integrable (fun x : ℝ=>Real.exp (-x))
      (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) := by
    simpa only [neg_one_mul,Complex.norm_exp,Complex.neg_re,Complex.mul_re,Complex.one_re,
      Complex.one_im,Complex.ofReal_re,Complex.ofReal_im,mul_one,one_mul,mul_zero,
      zero_mul,sub_zero] using hh.norm
  exact locallyFinite_of_exp_integrable _ he

/-- No new arbitrary measure is selected: this wraps the computed actual
point measure after its local finiteness and standard real-line regularity. -/
def actualPointRadon
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤) :
    WP.Probability.LocallyFiniteRadonMeasure ℝ := by
  let : IsLocallyFiniteMeasure
      (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) :=
    actual_point_locallyFinite Γ C E hG hE hf
  exact ⟨PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG),
    inferInstance,inferInstance⟩

/-- All original compact energy tests have a true finite point-spectrum
pairing. No signed-vague probability bridge or whole limiting law is used. -/
theorem actual_point_compact_test_integrable
    (Γ : Subgroup SL(2, ℝ)) [DiscreteTopology Γ] [IsCancelSMul Γ ℍ]
    (C : Cusps.CuspAtlas Γ) (E : Fin C.count→ℂ→ActualPDE.Surface Γ→ℂ)
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph Γ))
    (hE : EisensteinIdentification Γ C E) (hf : OrbitSurface.area Γ univ≠⊤)
    (F : CompactlySupportedContinuousMap ℝ ℝ) :
    Integrable F (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) := by
  let : IsLocallyFiniteMeasure
      (PartialSpectral.pointSpectralMeasure (ActualOperator.laplacian Γ hG)) :=
    actual_point_locallyFinite Γ C E hG hE hf
  exact F.continuous.integrable_of_hasCompactSupport F.hasCompactSupport

end WP.V5.Stage1.RegularizedHeat.SpectralCutoff
