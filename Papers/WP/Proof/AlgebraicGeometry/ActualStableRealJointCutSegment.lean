import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealLeadingBeta
import Papers.WP.Proof.AlgebraicGeometry.ActualStableRealJointCutGap

/-! Disintegrate by the sum of the two actual interior cuff lengths. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency false
set_option backward.isDefEq.respectTransparency.types false

open MeasureTheory Set WP.V5.GenuineChildCut

namespace WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments

open Leading

abbrev pos := (volume : Measure ℝ).restrict (Ioi 0)

def segment (n m : ℕ) (f : ℝ → ℝ) (u t : ℝ) :=
  if t ≤ u then M n t * M m (u-t) * f u else 0

theorem segment_measurable (n m : ℕ) {f : ℝ → ℝ} (hf : Measurable f) :
    Measurable (Function.uncurry (segment n m f)) := by
  unfold Function.uncurry segment
  apply Measurable.ite (measurableSet_le measurable_snd measurable_fst) _ measurable_const
  exact (((continuous_M n).measurable.comp measurable_snd).mul
    ((continuous_M m).measurable.comp (measurable_fst.sub measurable_snd))).mul
      (hf.comp measurable_fst)

theorem segment_integral (n m : ℕ) (f : ℝ → ℝ) {u : ℝ} (hu : 0 < u) :
    Integrable (segment n m f u) pos ∧
    (∫ t, segment n m f u t ∂pos) = M (n+m+1) u * f u := by
  let w := fun t : ℝ => M n t * M m (u-t) * f u
  have he : segment n m f u = (Iic u).indicator w := by
    funext t
    simp only [segment,indicator,mem_Iic,w]
  have hc : Continuous w := by unfold w; fun_prop
  have hs : Ioi (0 : ℝ) ∩ Iic u = Ioc 0 u := rfl
  unfold pos
  rw [he,integrable_indicator_iff measurableSet_Iic,setIntegral_indicator measurableSet_Iic,
    hs,← intervalIntegral.integral_of_le hu.le]
  constructor
  · unfold IntegrableOn
    rw [Measure.restrict_restrict measurableSet_Iic,inter_comm,hs]
    exact hc.integrableOn_Icc.mono_set Ioc_subset_Icc_self
  unfold w
  rw [intervalIntegral.integral_mul_const,Leading.convolution]

theorem segment_pos (n m : ℕ) (f : ℝ → ℝ) {u t : ℝ} (hu : 0 ≤ f u) (ht : 0 < t) :
    0 ≤ segment n m f u t := by
  unfold segment M
  split
  next h =>
    have : 0 ≤ u-t := sub_nonneg.mpr h
    positivity
  exact le_rfl

end WP.AlgebraicGeometry.MarkedCurves.StableReal.Joint.Cutting.Moments
