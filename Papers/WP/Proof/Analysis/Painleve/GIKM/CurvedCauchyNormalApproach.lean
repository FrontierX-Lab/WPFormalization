import Papers.WP.Proof.Analysis.Painleve.GIKM.CurvedCauchyRemainderL2
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The original off-curve Cauchy kernel as the contour is approached along its normal. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveCauchyActual

open Complex Set

lemma norm_curve_sub_tangent_at_le (γ δ : ℝ → ℂ) (x s L : ℝ)
    (hL : 0 ≤ L) (hDerivative : ∀ t ∈ uIcc x s, HasDerivAt γ (δ t) t)
    (hLip : ∀ t ∈ uIcc x s, ‖δ t - δ x‖ ≤ L * |t - x|) :
    ‖γ s - γ x - (((s - x : ℝ) : ℂ) * δ x)‖ ≤ L * |s - x| ^ 2 := by
  let F (t : ℝ) := γ t - t • δ x
  have hF (t : ℝ) (ht : t ∈ uIcc x s) : HasDerivWithinAt F (δ t - δ x) (uIcc x s) t :=
    ((hDerivative t ht).sub (by
      simpa only [one_smul, id_eq] using (hasDerivAt_id t).smul_const (δ x))).hasDerivWithinAt
  have hBound (t : ℝ) (ht : t ∈ uIcc x s) : |t - x| ≤ |s - x| := by
    rcases le_total x s with h | h
    · rw [uIcc_of_le h] at ht
      rw [abs_of_nonneg (sub_nonneg.mpr ht.1), abs_of_nonneg (sub_nonneg.mpr h)]
      linarith [ht.2]
    · rw [uIcc_comm, uIcc_of_le h] at ht
      rw [abs_of_nonpos (sub_nonpos.mpr ht.2), abs_of_nonpos (sub_nonpos.mpr h)]
      linarith [ht.1]
  have h := (convex_uIcc x s).norm_image_sub_le_of_norm_hasDerivWithin_le hF
    (fun t ht => (hLip t ht).trans (mul_le_mul_of_nonneg_left (hBound t ht) hL))
    left_mem_uIcc right_mem_uIcc
  have hEq : F s - F x = γ s - γ x - (((s - x : ℝ) : ℂ) * δ x) := by
    simp only [F, Complex.real_smul, ofReal_sub]
    ring
  rw [hEq, Real.norm_eq_abs] at h
  simpa only [pow_two, mul_assoc] using h

/-- Subtracting the actual straight normal approach leaves a uniformly
bounded kernel on a regular short arc, on either side of the contour. -/
theorem norm_curved_cauchy_normal_sub_straight_le
    (γ δ : ℝ → ℂ) (x s ε m L : ℝ) (hε : ε ≠ 0) (hm : 0 < m) (hL : 0 ≤ L)
    (hSlope : m ≤ ‖δ x‖) (hShort : 2 * L * |s - x| ≤ m)
    (hDerivative : ∀ t ∈ uIcc x s, HasDerivAt γ (δ t) t)
    (hLip : ∀ t ∈ uIcc x s, ‖δ t - δ x‖ ≤ L * |t - x|) :
    ‖δ s / (γ s - γ x - (ε : ℂ) * I * δ x) -
      ((((s - x : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹)‖ ≤ 4 * L / m := by
  let z : ℂ := ((s - x : ℝ) : ℂ) - (ε : ℂ) * I
  let r : ℂ := γ s - γ x - (((s - x : ℝ) : ℂ) * δ x)
  let d : ℂ := γ s - γ x - (ε : ℂ) * I * δ x
  have hzRe : z.re = s - x := by simp [z, mul_re]
  have hzIm : z.im = -ε := by simp [z, mul_im]
  have hReal : |s - x| ≤ ‖z‖ := by rw [← hzRe]; exact abs_re_le_norm _
  have hImag : |ε| ≤ ‖z‖ := by
    have h := abs_im_le_norm z
    rwa [hzIm, abs_neg] at h
  have hz : 0 < ‖z‖ := (abs_pos.mpr hε).trans_le hImag
  have hr : ‖r‖ ≤ L * |s - x| ^ 2 :=
    norm_curve_sub_tangent_at_le γ δ x s L hL hDerivative hLip
  have hdEq : d = z * δ x + r := by dsimp [d, z, r]; ring
  have hErr : ‖r‖ ≤ (m / 2) * ‖z‖ := calc
    _ ≤ (L * |s - x|) * |s - x| := by simpa only [pow_two, mul_assoc] using hr
    _ ≤ (m / 2) * |s - x| := mul_le_mul_of_nonneg_right (by linarith) (abs_nonneg _)
    _ ≤ _ := mul_le_mul_of_nonneg_left hReal (by positivity)
  have hChord : (m / 2) * ‖z‖ ≤ ‖d‖ := by
    have hmain : m * ‖z‖ ≤ ‖z * δ x‖ := by
      rw [norm_mul, mul_comm m]
      exact mul_le_mul_of_nonneg_left hSlope (norm_nonneg _)
    have htriangle : ‖z * δ x‖ ≤ ‖d‖ + ‖r‖ := by
      have he : z * δ x = d - r := by rw [hdEq, add_sub_cancel_right]
      rw [he]
      exact norm_sub_le _ _
    linarith
  have hd : 0 < ‖d‖ := (mul_pos (by positivity : 0 < m / 2) hz).trans_le hChord
  have hDelta : ‖δ s - δ x‖ ≤ L * |s - x| := hLip s right_mem_uIcc
  have hNum : ‖δ s * z - d‖ ≤ 2 * L * ‖z‖ ^ 2 := by
    have he : δ s * z - d = (δ s - δ x) * z - r := by rw [hdEq]; ring
    have hD : ‖(δ s - δ x) * z‖ ≤ L * ‖z‖ ^ 2 := by
      rw [norm_mul, pow_two, ← mul_assoc]
      exact mul_le_mul_of_nonneg_right
        (hDelta.trans (mul_le_mul_of_nonneg_left hReal hL)) (norm_nonneg _)
    have hr' : ‖r‖ ≤ L * ‖z‖ ^ 2 :=
      hr.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (abs_nonneg _) hReal 2) hL)
    rw [he]
    linarith [(norm_sub_le ((δ s - δ x) * z) r).trans (add_le_add hD hr')]
  change ‖δ s / d - z⁻¹‖ ≤ 4 * L / m
  rw [← one_div, div_sub_div _ _ (norm_pos_iff.mp hd) (norm_pos_iff.mp hz), mul_one,
    norm_div, norm_mul]
  apply (div_le_iff₀ (mul_pos hd hz)).mpr
  calc
    _ ≤ 2 * L * ‖z‖ ^ 2 := hNum
    _ = (4 * L / m) * ((m / 2) * ‖z‖ * ‖z‖) := by field_simp [hm.ne']; ring
    _ ≤ _ := mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right hChord hz.le)
      (div_nonneg (by positivity) hm.le)

open Filter MeasureTheory
open scoped Topology

/-- The remainder for the exact displaced spectral point on the actual normal. -/
def curvedCauchyNormalRemainder (γ δ : ℝ → ℂ) (x ε s : ℝ) : ℂ :=
  δ s / (γ s - γ x - (ε : ℂ) * I * δ x) -
    ((((s - x : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹)

/-- The original off-curve remainder converges to the literal curved
boundary remainder from either side of a sufficiently short regular arc. -/
theorem tendsto_curved_cauchy_normal_remainder_integral
    (γ δ : ℝ → ℂ) {a b x m L : ℝ} (hx : x ∈ Icc a b) (hm : 0 < m) (hL : 0 ≤ L)
    (hγ : Measurable γ) (hδ : Measurable δ) (hSlope : m ≤ ‖δ x‖)
    (hShort : ∀ s ∈ Icc a b, 2 * L * |s - x| ≤ m)
    (hDerivative : ∀ t ∈ Icc a b, HasDerivAt γ (δ t) t)
    (hLipschitz : ∀ t ∈ Icc a b, ‖δ t - δ x‖ ≤ L * |t - x|)
    (hChord : ∀ s ∈ Icc a b, m * |s - x| ≤ ‖γ s - γ x‖)
    {f : ℝ → ℂ} (hf : Measurable f) (hi : IntegrableOn f (Icc a b)) :
    Tendsto (fun ε : ℝ => ∫ s in Icc a b, curvedCauchyNormalRemainder γ δ x ε s * f s)
      (𝓝[≠] (0 : ℝ)) (𝓝 (∫ s in Icc a b, curvedCauchyRemainder γ δ (x, s) * f s)) := by
  let μ : Measure ℝ := volume.restrict (Icc a b)
  apply tendsto_integral_filter_of_dominated_convergence (μ := μ) (fun s => (4 * L / m) * ‖f s‖)
  · apply Eventually.of_forall
    intro ε
    have hmeas : Measurable (fun s => curvedCauchyNormalRemainder γ δ x ε s) := by
      unfold curvedCauchyNormalRemainder
      fun_prop
    exact (hmeas.mul hf).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with ε hε
    have hε' : ε ≠ 0 := hε
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc] with s hs
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_right
      (norm_curved_cauchy_normal_sub_straight_le γ δ x s ε m L hε' hm hL hSlope (hShort s hs)
        (fun t ht => hDerivative t (uIcc_subset_Icc hx hs ht))
        (fun t ht => hLipschitz t (uIcc_subset_Icc hx hs ht))) (norm_nonneg _)
  · exact hi.norm.const_mul _
  · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Icc, μ.ae_ne x] with s hs hne
    have hu : γ s - γ x ≠ 0 :=
      norm_pos_iff.mp ((mul_pos hm (abs_pos.mpr (sub_ne_zero.mpr hne))).trans_le (hChord s hs))
    have hv : (((s - x : ℝ) : ℂ)) ≠ 0 := ofReal_ne_zero.mpr (sub_ne_zero.mpr hne)
    have hDen₁ : Continuous (fun ε : ℝ => γ s - γ x - (ε : ℂ) * I * δ x) := by fun_prop
    have hDen₂ : Continuous (fun ε : ℝ => (((s - x : ℝ) : ℂ) - (ε : ℂ) * I)) := by fun_prop
    have hOne : ContinuousAt (fun ε : ℝ => δ s / (γ s - γ x - (ε : ℂ) * I * δ x)) 0 :=
      continuousAt_const.div hDen₁.continuousAt (by simpa using hu)
    have hTwo : ContinuousAt (fun ε : ℝ => (((s - x : ℝ) : ℂ) - (ε : ℂ) * I)⁻¹) 0 :=
      hDen₂.continuousAt.inv₀ (by simpa using hv)
    have hFull : ContinuousAt (fun ε => curvedCauchyNormalRemainder γ δ x ε s * f s) 0 :=
      (hOne.sub hTwo).mul continuousAt_const
    have ht : Tendsto (fun ε => curvedCauchyNormalRemainder γ δ x ε s * f s)
        (𝓝[≠] (0 : ℝ)) (𝓝 (curvedCauchyNormalRemainder γ δ x 0 s * f s)) :=
      hFull.tendsto.mono_left nhdsWithin_le_nhds
    simpa only [curvedCauchyNormalRemainder, curvedCauchyRemainder, ofReal_zero, zero_mul,
      sub_zero, ofReal_sub] using ht

end WP.Analysis.PainleveCauchyActual
