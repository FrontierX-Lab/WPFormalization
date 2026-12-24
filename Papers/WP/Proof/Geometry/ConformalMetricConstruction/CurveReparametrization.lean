import Papers.WP.Proof.Geometry.ConformalMetricConstruction.Elementary
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import Papers.WP.Proof.Geometry.ConformalMetricConstruction.CurveSpeed
import Mathlib.Analysis.SpecialFunctions.SmoothTransition
import Mathlib.MeasureTheory.Integral.IntervalIntegral.IntegrationByParts

/-! Time reversal and stationary reparametrization of the original weighted curves. -/

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  {A : CountableAtlas M} (w : AtlasWeight M A)

/-- Reparameterizing the original globally C¹ curve retains its exact
original competitor class in every original chart. -/
theorem isC1Curve_comp_real {γ : ℝ → M} (hγ : IsC1Curve A γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ 1 φ) : IsC1Curve A (γ ∘ φ) := by
  refine ⟨hγ.1.comp hφ.continuous, fun i ↦ ?_⟩
  exact (hγ.2 i).comp hφ.contDiffOn (fun _ ht ↦ ht)

/-- The exact physical speed is multiplied by the absolute value of the
actual time derivative, even for a decreasing parameter. -/
theorem curveSpeed_comp_real {γ : ℝ → M} (hγ : IsC1Curve A γ) {φ : ℝ → ℝ}
    {t c : ℝ} (hφ : HasDerivAt φ c t) :
    curveSpeed w (γ ∘ φ) t = |c| * curveSpeed w γ (φ t) := by
  let i := chartIndex A (γ (φ t))
  have hi : φ t ∈ γ ⁻¹' (A.chart i).source := chartIndex_mem A (γ (φ t))
  have hOpen := (A.chart i).open_source.preimage hγ.1
  have hD := ((hγ.2 i).contDiffAt (hOpen.mem_nhds hi)).differentiableAt (by simp)
  have hComp := hD.hasFDerivAt.comp t hφ.hasFDerivAt
  have hDerivative : fderiv ℝ ((A.chart i) ∘ (γ ∘ φ)) t 1 =
      c • fderiv ℝ ((A.chart i) ∘ γ) (φ t) 1 := by
    rw [show (A.chart i) ∘ (γ ∘ φ) = ((A.chart i) ∘ γ) ∘ φ from rfl, hComp.fderiv]
    change fderiv ℝ ((A.chart i) ∘ γ) (φ t) ((1 : ℝ) • c) = _
    simp
  change coordinateSpeed w i ((A.chart i) (γ (φ t)))
    (fderiv ℝ ((A.chart i) ∘ (γ ∘ φ)) t 1) = _
  rw [hDerivative]
  simp only [coordinateSpeed, curveSpeed, i, norm_smul, Real.norm_eq_abs]
  ring

/-- The original global C¹ path class and physical length are invariant
under reversal of time on the exact unit interval. -/
theorem original_curve_length_reverse {γ : ℝ → M} (hγ : IsC1Curve A γ) :
    curveLength w (γ ∘ fun t ↦ 1 - t) = curveLength w γ := by
  let e := ((Homeomorph.neg ℝ).trans (Homeomorph.addLeft (1 : ℝ))).toMeasurableEquiv
  have he (t : ℝ) : e t = 1 - t := by simp [e, sub_eq_add_neg]
  have hMap : MeasurePreserving e (volume : Measure ℝ) volume :=
    (measurePreserving_add_left (volume : Measure ℝ) (1 : ℝ)).comp
      (Measure.measurePreserving_neg (volume : Measure ℝ))
  have hSet : e ⁻¹' Icc (0 : ℝ) 1 = Icc 0 1 := by
    ext t
    simp only [mem_preimage, mem_Icc, he]
    constructor <;> intro h <;> constructor <;> linarith [h.1, h.2]
  have hRev (t : ℝ) : HasDerivAt (fun x : ℝ ↦ 1 - x) (-1) t := by
    exact (hasDerivAt_id t).const_sub 1
  simp only [curveLength, curveSpeed_comp_real w hγ (hRev _), abs_neg, abs_one, one_mul]
  simpa only [hSet, he] using hMap.setLIntegral_comp_preimage_emb e.measurableEmbedding
    (fun t ↦ ENNReal.ofReal (curveSpeed w γ t)) (Icc (0 : ℝ) 1)

/-- Symmetry of the original path infimum follows without any compactness,
completeness or substituted distance. -/
theorem original_intrinsicEDist_comm (p q : M) : intrinsicEDist w p q = intrinsicEDist w q p := by
  suffices h : ∀ x y : M, intrinsicEDist w x y ≤ intrinsicEDist w y x from
    le_antisymm (h p q) (h q p)
  intro x y
  simp only [intrinsicEDist, le_iInf_iff]
  intro γ hγ h0 h1
  have hφ : ContDiff ℝ 1 (fun t : ℝ ↦ 1 - t) := contDiff_const.sub contDiff_id
  have h := intrinsicEDist_le_curveLength w (isC1Curve_comp_real hγ hφ)
    (by simpa using h1) (by simpa using h0)
  exact h.trans_eq (original_curve_length_reverse w hγ)

end WP.V5.Geometry.ConformalNormal.MetricConstruction

noncomputable section
set_option autoImplicit false
open Filter MeasureTheory Set
open scoped ContDiff ENNReal Manifold Topology

namespace WP.V5.Geometry.ConformalNormal.MetricConstruction

variable {M : Type*} [TopologicalSpace M] [ChartedSpace ℂ M]
  [IsManifold 𝓘(ℂ, ℂ) ω M] {A : CountableAtlas M} (w : AtlasWeight M A)

omit [IsManifold 𝓘(ℂ, ℂ) ω M] in
theorem original_curveSpeed_nonnegative (γ : ℝ → M) (t : ℝ) : 0 ≤ curveSpeed w γ t := by
  unfold curveSpeed coordinateSpeed
  exact mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _)

/-- The original nonnegative physical speed has the same integral in the
extended nonnegative and ordinary real interval representations. -/
theorem original_curveLength_eq_intervalIntegral {γ : ℝ → M} (hγ : IsC1Curve A γ) :
    curveLength w γ = ENNReal.ofReal (∫ t in (0 : ℝ)..1, curveSpeed w γ t) := by
  let f := curveSpeed w γ
  have hf : Continuous f := continuous_curveSpeed w hγ
  have hfi : Integrable f (volume.restrict (Icc (0 : ℝ) 1)) :=
    hf.continuousOn.integrableOn_compact isCompact_Icc
  have hnn : 0 ≤ᵐ[volume.restrict (Icc (0 : ℝ) 1)] f :=
    ae_of_all _ (original_curveSpeed_nonnegative w γ)
  rw [curveLength, ← ofReal_integral_eq_lintegral_ofReal hfi hnn,
    intervalIntegral.integral_of_le zero_le_one]
  congr 1
  exact setIntegral_congr_set Ioc_ae_eq_Icc.symm

/-- A smooth increasing unit-interval time change leaves the genuine length
unchanged, including when the time change is flat at both ends. -/
theorem original_curveLength_comp_monotone {γ : ℝ → M} (hγ : IsC1Curve A γ) {φ : ℝ → ℝ}
    (hφ : ContDiff ℝ ∞ φ) (hMono : Monotone φ) (h0 : φ 0 = 0) (h1 : φ 1 = 1) :
    curveLength w (γ ∘ φ) = curveLength w γ := by
  have hφ₁ : ContDiff ℝ 1 φ := hφ.of_le (by simp)
  have hφD := hφ₁.differentiable one_ne_zero
  have hC : IsC1Curve A (γ ∘ φ) := isC1Curve_comp_real hγ hφ₁
  rw [original_curveLength_eq_intervalIntegral w hC, original_curveLength_eq_intervalIntegral w hγ]
  congr 1
  have hSpeed (t : ℝ) : curveSpeed w (γ ∘ φ) t = curveSpeed w γ (φ t) * deriv φ t := by
    rw [curveSpeed_comp_real w hγ (hφD t).hasDerivAt,
      abs_of_nonneg (hMono.deriv_nonneg (x := t)), mul_comm]
  simp_rw [hSpeed]
  simpa only [Function.comp_apply, h0, h1] using
    (intervalIntegral.integral_comp_mul_deriv (a := 0) (b := 1)
      (f := φ) (g := curveSpeed w γ) (fun t _ ↦ (hφD t).hasDerivAt)
      (hφ₁.continuous_deriv le_rfl).continuousOn (continuous_curveSpeed w hγ))

/-- A smooth time map that uses the same unit interval and is stationary
near each endpoint. -/
def original_flat_time (t : ℝ) : ℝ := Real.smoothTransition (2 * t - 1 / 2)

theorem original_flat_time_zero {t : ℝ} (ht : t ≤ 1 / 4) : original_flat_time t = 0 :=
  Real.smoothTransition.zero_of_nonpos (by linarith)

theorem original_flat_time_one {t : ℝ} (ht : 3 / 4 ≤ t) : original_flat_time t = 1 :=
  Real.smoothTransition.one_of_one_le (by linarith)

/-- The exact global C¹ competitors may be replaced by ones stationary
near both ends, with the very same length and endpoint values. -/
theorem exists_original_flat_curve {γ : ℝ → M} (hγ : IsC1Curve A γ) :
    ∃ β : ℝ → M, IsC1Curve A β ∧ β 0 = γ 0 ∧ β 1 = γ 1 ∧
      curveLength w β = curveLength w γ ∧
      (∀ t ≤ 1 / 4, β t = γ 0) ∧ ∀ t ≥ 3 / 4, β t = γ 1 := by
  have hφ : ContDiff ℝ ∞ original_flat_time := by
    apply Real.smoothTransition.contDiff.comp
    exact (contDiff_const.mul contDiff_id).sub contDiff_const
  have hMono : Monotone original_flat_time := Real.smoothTransition.monotone.comp (fun a b h ↦ by
    change 2 * a - 1 / 2 ≤ 2 * b - 1 / 2
    linarith)
  have h0 : original_flat_time 0 = 0 := original_flat_time_zero (by norm_num)
  have h1 : original_flat_time 1 = 1 := original_flat_time_one (by norm_num)
  refine ⟨γ ∘ original_flat_time, isC1Curve_comp_real hγ (hφ.of_le (by simp)), ?_, ?_,
    original_curveLength_comp_monotone w hγ hφ hMono h0 h1, ?_, ?_⟩
  · simp [h0]
  · simp [h1]
  · intro t ht
    simp [original_flat_time_zero ht]
  · intro t ht
    simp [original_flat_time_one ht]

end WP.V5.Geometry.ConformalNormal.MetricConstruction
