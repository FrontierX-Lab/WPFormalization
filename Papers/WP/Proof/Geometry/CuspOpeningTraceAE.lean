import Papers.WP.Proof.Geometry.CuspOpeningInterpolation
import Mathlib.Analysis.Calculus.Rademacher
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! The original Lipschitz seam traces have the two derivatives required by
(O.6) at almost every height. The changed seam preserves null preimages
because its actual derivative is bounded below by one. -/

noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 1000000
open Set MeasureTheory Filter
open scoped Topology ENNReal

namespace WP.V5.CuspOpening

/-- Extend the physical logarithmic trace to the real line. Its values on
positive heights are exactly the original physical trace. -/
def logOpeningTrace (f : ℝ → ℝ) (y : ℝ) : ℝ := f (Real.log y)

theorem logOpeningTrace_lipschitz_in_log {f : ℝ → ℝ} {M : NNReal}
    (hM : LipschitzWith M f) :
    LipschitzWith M (fun t => logOpeningTrace f (Real.exp t)) := by
  simpa only [logOpeningTrace,Real.log_exp] using hM

theorem logOpeningTrace_measurable {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    Measurable (logOpeningTrace f) := hM.continuous.measurable.comp Real.measurable_log

private theorem logOpeningTrace_bad_heights_null {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    volume {y : ℝ | 0 < y ∧ ¬ DifferentiableAt ℝ (logOpeningTrace f) y} = 0 := by
  let bad : Set ℝ := {s | ¬ DifferentiableAt ℝ f s}
  have hbad : volume bad = 0 := ae_iff.mp
    (hM.ae_differentiableAt (μ:=(volume:Measure ℝ)))
  apply measure_mono_null (t := Real.exp '' bad) ?_
    (addHaar_image_eq_zero_of_differentiableOn_of_addHaar_eq_zero volume
      Real.differentiable_exp.differentiableOn hbad)
  intro y hy
  refine ⟨Real.log y,?_,Real.exp_log hy.1⟩
  intro h
  exact hy.2 (h.comp y (Real.differentiableAt_log hy.1.ne'))

/-- The changed seam height expands distances locally by at least one;
in particular there is no singular pullback of a null exception set. -/
theorem seamHeight_deriv_ge_one {d y : ℝ} (hd : 0 < d) (hy : 0 ≤ y)
    (hsmall : d*y ≤ 1/4) : 1 ≤ deriv (seamHeight d) y := by
  rw [(hasDerivAt_seamHeight hd hy hsmall).deriv]
  let a := 1-d*wedgeWidth d y
  have ha := seam_denominator_bounds hd hy hsmall
  have ha₀ : 0 < a := by linarith only [ha.1]
  have ha₁ : a ≤ 1 := ha.2
  have hw₀ := (wedgeWidth_deriv_bounds hd hy hsmall).1
  change 1 ≤ (a+y*d*deriv (wedgeWidth d) y)/a^2
  rw [le_div_iff₀ (sq_pos_of_pos ha₀),one_mul]
  exact (by nlinarith only [mul_nonneg ha₀.le (sub_nonneg.mpr ha₁)] : a^2 ≤ a).trans
    (le_add_of_nonneg_right (mul_nonneg (mul_nonneg hy hd.le) hw₀))

private theorem seamHeight_preimage_null {d Y : ℝ} (hd : 0 < d)
    (hDY : d*Y ≤ 1/4) {S : Set ℝ} (hS : volume S = 0) :
    (volume.restrict (Ioc 0 Y)) ((seamHeight d) ⁻¹' S) = 0 := by
  let U := toMeasurable volume S
  have hU : MeasurableSet U := measurableSet_toMeasurable _ _
  have hU₀ : volume U = 0 := (measure_toMeasurable (μ:=volume) S).trans hS
  have hM : Measurable (seamHeight d) := by
    unfold seamHeight wedgeWidth
    fun_prop
  let E : Set ℝ := (seamHeight d) ⁻¹' U ∩ Ioc 0 Y
  have hE : MeasurableSet E := (hM hU).inter measurableSet_Ioc
  have hSmall (y : ℝ) (hy : y ≤ Y) : d*y ≤ 1/4 :=
    (mul_le_mul_of_nonneg_left hy hd.le).trans hDY
  have hD (y : ℝ) (hy : y ∈ Icc 0 Y) :
      HasDerivAt (seamHeight d) (deriv (seamHeight d) y) y := by
    have h := hasDerivAt_seamHeight hd hy.1 (hSmall y hy.2)
    rw [h.deriv]
    exact h
  have hStrict : StrictMonoOn (seamHeight d) (Icc 0 Y) := by
    apply strictMonoOn_of_deriv_pos (convex_Icc 0 Y)
      (fun y hy => (hD y hy).continuousAt.continuousWithinAt)
    intro y hy
    have hy' : y ∈ Icc 0 Y := interior_subset hy
    exact one_pos.trans_le (seamHeight_deriv_ge_one hd hy'.1 (hSmall y hy'.2))
  have hEcc : E ⊆ Icc 0 Y := fun _ hy => Ioc_subset_Icc_self hy.2
  have hIm : volume ((seamHeight d) '' E) = 0 := measure_mono_null
    (by rintro _ ⟨z,hz,rfl⟩; exact hz.1) hU₀
  have hJ := lintegral_image_eq_lintegral_abs_deriv_mul hE
    (fun y hy => (hD y (hEcc hy)).hasDerivWithinAt)
    (hStrict.injOn.mono hEcc) (fun _ => (1:ℝ≥0∞))
  simp only [mul_one,lintegral_const,one_mul,Measure.restrict_apply_univ,hIm] at hJ
  have hE₀ : volume E = 0 := by
    apply le_antisymm _ bot_le
    calc
      _ = ∫⁻ _ in E, (1:ℝ≥0∞) := by simp
      _ ≤ ∫⁻ y in E, ENNReal.ofReal |deriv (seamHeight d) y| := by
        apply lintegral_mono_ae
        filter_upwards [ae_restrict_mem hE] with y hy
        have hy' := hEcc hy
        have hf := seamHeight_deriv_ge_one hd hy'.1 (hSmall y hy'.2)
        rw [←ENNReal.ofReal_one]
        exact ENNReal.ofReal_le_ofReal (hf.trans (le_abs_self _))
      _ = 0 := hJ.symm
  apply measure_mono_null (preimage_mono (subset_toMeasurable volume S))
    (t := (seamHeight d) ⁻¹' U)
  rw [Measure.restrict_apply (hM hU)]
  exact hE₀

theorem opening_log_traces_differentiable_ae {d Y : ℝ} (hd : 0 < d)
    (hDY : d*Y ≤ 1/4) {f : ℝ → ℝ} {M : NNReal} (hM : LipschitzWith M f) :
    ∀ᵐ y ∂volume.restrict (Ioc 0 Y),
      DifferentiableAt ℝ (logOpeningTrace f) y ∧
        DifferentiableAt ℝ (logOpeningTrace f) (seamHeight d y) := by
  let S := {y : ℝ | 0 < y ∧ ¬ DifferentiableAt ℝ (logOpeningTrace f) y}
  have hS : volume S = 0 := logOpeningTrace_bad_heights_null hM
  have h₀ : ∀ᵐ y ∂volume.restrict (Ioc 0 Y), y ∉ S := by
    apply ae_iff.mpr
    simp only [not_not]
    exact le_antisymm ((Measure.restrict_le_self (μ:=volume) (s:=Ioc 0 Y)) S |>.trans hS.le) bot_le
  have h₁ : ∀ᵐ y ∂volume.restrict (Ioc 0 Y), seamHeight d y ∉ S := by
    apply ae_iff.mpr
    simp only [not_not]
    change (volume.restrict (Ioc 0 Y)) ((seamHeight d) ⁻¹' S) = 0
    exact seamHeight_preimage_null hd hDY hS
  filter_upwards [ae_restrict_mem measurableSet_Ioc,h₀,h₁] with y hy hy₀ hy₁
  have hSmall := (mul_le_mul_of_nonneg_left hy.2 hd.le).trans hDY
  have hpos := hy.1.trans_le (seamHeight_bounds hd hy.1.le hSmall).1
  exact ⟨by_contra fun h => hy₀ ⟨hy.1,h⟩,by_contra fun h => hy₁ ⟨hpos,h⟩⟩

end WP.V5.CuspOpening
