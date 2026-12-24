import Papers.WP.Proof.Geometry.ActualCuspCutoff.FilledFaceEnergy
import Papers.WP.Proof.Geometry.ActualFermiNeumann.ApprovedDictionaries
import Papers.WP.Proof.Geometry.ActualModifiedArea.MassNorm

/-! Restrict a compactified Lipschitz plateau to the original cusped
operator. The denominator sees original area and the numerator has
the conformal energy certificate from the compactification. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped UpperHalfPlane MatrixGroups ENNReal Classical BigOperators

namespace WP.V5.Spectral.PlanarCutoffs

open WP.V5.Local WP.V5.Local.Representation WP.V5.Local.WPSource
open WP.Geometry.HyperbolicModel WP.V5.Local.ConformalWitness.CuspDiskFamily
open WP.V5.Spectral.ActualFilledNormal WP.V5.Spectral.FilledWeightCocycle
open WP.V5.Spectral.FilledWeightArea WP.V5.Spectral.ModifiedArea WP.V5.Spectral.ShortCollarSelection
open WP.V5.Geometry.ConformalNormal
open WP.V5.Stage1.FermiCollar.ClassicalTargets WP.V5.Stage1.FermiCollar.ApprovedClassical
open WP.V5.Task2.CriticalMoving

variable {Γ : SurfaceGroup} {n : ℕ} (C : LabelledCuspGeometry Γ n)
local instance : DiscreteTopology C.lift.group := C.discrete
local instance : IsCancelSMul C.lift.group ℍ := C.free
local instance : MeasurableSpace (FilledPoint C.lift.group) := borel _
local instance : BorelSpace (FilledPoint C.lift.group) := ⟨rfl⟩

theorem original_form_of_filled_capacitor
    (hG : PartialSpectral.GraphSingleValued (ActualOperator.closedDifferentialGraph C.lift.group))
    {I : Type*} [Fintype I] (root : FilledPoint C.lift.group)
    (F : (sourcePointed C root).Carrier → ℝ) (L : NNReal)
    (hF : let X := sourcePointed C root; letI : MetricSpace X := X.metric; LipschitzWith L F)
    (hUnit : ∀ p, F p ∈ Icc (0:ℝ) 1)
    (U : I → Set (FilledPoint C.lift.group)) (K : I → NNReal)
    (hU : ∀ i, IsOpen (U i))
    (hK : let X := sourcePointed C root; letI : MetricSpace X := X.metric;
      ∀ i, LipschitzOnWith (K i) F (U i))
    (hCover : ∀ᵐ p ∂areaMeasure (actualWeight C), ∃ i, p ∈ U i)
    (A : Set (FilledPoint C.lift.group)) (hA : MeasurableSet A) (hOne : EqOn F (fun _ => 1) A) :
    let S := C.lift.group
    let f (q : ActualPDE.Surface S) := (F (oldPoint S q) : ℂ)
    let μ := ActualPDE.surfaceArea S
    ∃ hf : MemLp f 2 μ,
      let e := WP.V5.DenseSpectral.ActualDualEnergy.energy S hG (hf.toLp f)
      e ≤ ∑ i : I, ENNReal.ofReal (2*(K i : ℝ)^2) * areaMeasure (actualWeight C) (U i) ∧
      e < ⊤ ∧
      (μ (oldPoint S ⁻¹' A)).toReal ≤ ‖hf.toLp f‖ ^ 2 := by
  intro S f μ
  let : MetricSpace (sourcePointed C root).Carrier := (sourcePointed C root).metric
  have hOld : Continuous (fun q : ActualPDE.Surface S => F (oldPoint S q)) :=
    hF.continuous.comp (continuous_oldPoint S)
  let : IsFiniteMeasure μ := ⟨lt_top_iff_ne_top.mpr (source_actual_area_finite C)⟩
  have hf : MemLp f 2 μ := by
    have hCont : Continuous f := Complex.continuous_ofReal.comp hOld
    refine MemLp.of_bound hCont.aestronglyMeasurable 1 (Filter.Eventually.of_forall fun q => ?_)
    change ‖(F (oldPoint S q) : ℂ)‖ ≤ 1
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_nonneg (hUnit _).1]
    exact (hUnit _).2
  have hEnergy := filled_piecewise_lipschitz_old_weak_energy C root F L hF U K hU hK hCover
  have hEq := actual_form_dictionary S hG f hf
  let M := areaMeasure (actualWeight C)
  have hArea : M univ ≠ ⊤ := by
    change areaMeasure (actualWeight C) univ ≠ ⊤
    rw [actual_weight_area_eq_modified_measure C]
    exact modified_area_finite C
  have hFin :
      (∑ i : I, ENNReal.ofReal (2*(K i : ℝ)^2) * M (U i)) < ⊤ := by
    apply ENNReal.sum_lt_top.mpr
    intro i _
    exact ENNReal.mul_lt_top ENNReal.ofReal_lt_top
      ((measure_mono (subset_univ _)).trans_lt (lt_top_iff_ne_top.mpr hArea))
  refine ⟨hf,hEq.le.trans hEnergy, (hEq.le.trans hEnergy).trans_lt hFin, ?_⟩
  let V := oldPoint S ⁻¹' A
  have hV : MeasurableSet V := hA.preimage (continuous_oldPoint S).measurable
  have hInt : Integrable (fun q => ‖f q‖ ^ 2) μ :=
    (memLp_two_iff_integrable_sq_norm hf.aestronglyMeasurable).mp hf
  have hNorm : ‖hf.toLp f‖ ^ 2 = ∫ q, ‖f q‖ ^ 2 ∂μ := by
    have hN : 0 ≤ ∫ q, ‖f q‖ ^ 2 ∂μ := integral_nonneg (fun _ => sq_nonneg _)
    rw [Lp.norm_toLp,hf.eLpNorm_eq_integral_rpow_norm (by norm_num) (by norm_num)]
    simp only [ENNReal.toReal_ofNat,Real.rpow_two,show (2:ℝ)⁻¹ = 1/2 by norm_num]
    rw [←Real.sqrt_eq_rpow,ENNReal.toReal_ofReal (Real.sqrt_nonneg _),Real.sq_sqrt hN]
  rw [hNorm]
  calc
    _ = ∫ q, V.indicator (fun _ => (1:ℝ)) q ∂μ := by
      change (μ V).toReal = ∫ q, V.indicator (fun _ => (1:ℝ)) q ∂μ
      rw [integral_indicator hV]
      simp [Measure.real_def]
    _ ≤ _ := by
      apply integral_mono ((integrable_const (1:ℝ)).indicator hV) hInt
      intro q
      change V.indicator (fun _ => (1:ℝ)) q ≤ ‖f q‖^2
      by_cases hq : q ∈ V
      · rw [indicator_of_mem hq, show f q = 1 by
          change (F (oldPoint S q) : ℂ) = 1
          rw [hOne hq,Complex.ofReal_one],norm_one,one_pow]
      · rw [indicator_of_notMem hq]
        exact sq_nonneg _

end WP.V5.Spectral.PlanarCutoffs
