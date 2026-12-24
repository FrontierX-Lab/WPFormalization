import Math.Probability.BrownianMinimumReflection
import Papers.WP.Proof.Probability.StandardWiener
import Mathlib.MeasureTheory.Integral.Lebesgue.Sub

/-! The positive-half-line heat kernel on the original Wiener path law.
The endpoint is sampled from the same path which survives the barrier. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 700000

open Set MeasureTheory ProbabilityTheory
open scoped NNReal ENNReal

namespace WP.Probability.Wiener

private abbrev WienerPath := C(ℝ≥0, ℝ)
private abbrev W := standardWienerPathLaw.toMeasure

private def wienerSurvival (T : ℝ≥0) (x : ℝ) : Set WienerPath :=
  {B | ∀ t : ℝ≥0, t ≤ T → 0 ≤ x + B t}

/-- Endpoint law restricted to trajectories above the lower barrier.
The starting height is added to the original zero-start path. -/
def killedWienerEndpoint (T : ℝ≥0) (x : ℝ) : Measure ℝ :=
  (W.restrict (wienerSurvival T x)).map (fun B => x + B T)

private theorem killedWienerEndpoint_tail (T : ℝ≥0) (x y : ℝ) :
    killedWienerEndpoint T x (Ici y) =
      W {B | (∀ t : ℝ≥0, t ≤ T → 0 ≤ x + B t) ∧ y ≤ x + B T} := by
  have hEnd : Measurable (fun B : WienerPath => x + B T) :=
    measurable_const.add (ContinuousMap.measurable_eval T)
  rw [killedWienerEndpoint, Measure.map_apply hEnd measurableSet_Ici,
    Measure.restrict_apply (hEnd measurableSet_Ici)]
  congr 1
  ext B
  simp [wienerSurvival, and_comm]

private theorem gaussianPDF_reflection_le (T : ℝ≥0) (x z : ℝ) (hx : 0 ≤ x) (hz : 0 ≤ z) :
    gaussianPDF (-x) T z ≤ gaussianPDF x T z := by
  apply ENNReal.ofReal_le_ofReal
  unfold gaussianPDFReal
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  apply Real.exp_le_exp.mpr
  apply div_le_div_of_nonneg_right _ (by positivity)
  nlinarith only [mul_nonneg hx hz]

/-- Reflection gives the literal killed heat density on the positive
half-line for the original Wiener path, including the normalization. -/
theorem killedWienerEndpoint_eq_withDensity (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x) :
    killedWienerEndpoint T x = (volume.restrict (Ici (0:ℝ))).withDensity
      (fun z => gaussianPDF x T z - gaussianPDF (-x) T z) := by
  let f := gaussianPDF x T
  let g := gaussianPDF (-x) T
  let K := killedWienerEndpoint T x
  let R := (volume.restrict (Ici (0:ℝ))).withDensity (fun z => f z - g z)
  change K = R
  let _ : IsFiniteMeasure K := by dsimp [K, killedWienerEndpoint]; infer_instance
  have hRtail (y : ℝ) (hy : 0 ≤ y) : R (Ici y) = gaussianReal x T (Ici y) -
      gaussianReal (-x) T (Ici y) := by
    have hfg : ∀ᵐ z ∂volume.restrict (Ici y), g z ≤ f z :=
      (ae_restrict_mem measurableSet_Ici).mono fun z hz =>
        gaussianPDF_reflection_le T x z hx (hy.trans hz)
    have hFinite : (∫⁻ z in Ici y, g z) ≠ ∞ := by
      rw [← withDensity_apply _ measurableSet_Ici]
      change (volume.withDensity (gaussianPDF (-x) T)) (Ici y) ≠ ∞
      rw [← gaussianReal_of_var_ne_zero _ hT.ne']
      exact measure_ne_top _ _
    change ((volume.restrict (Ici (0:ℝ))).withDensity (fun z => f z - g z)) (Ici y) = _
    rw [withDensity_apply _ measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_left.mpr (Ici_subset_Ici.mpr hy),
      lintegral_sub (measurable_gaussianPDF (-x) T) hFinite hfg,
      ← withDensity_apply _ measurableSet_Ici, ← withDensity_apply _ measurableSet_Ici]
    change (volume.withDensity (gaussianPDF x T)) (Ici y) -
      (volume.withDensity (gaussianPDF (-x) T)) (Ici y) = _
    rw [← gaussianReal_of_var_ne_zero _ hT.ne', ← gaussianReal_of_var_ne_zero _ hT.ne']
  have hTail (y : ℝ) (hy : 0 ≤ y) : K (Ici y) = R (Ici y) := by
    rw [hRtail y hy]
    change killedWienerEndpoint T x (Ici y) = _
    rw [killedWienerEndpoint_tail]
    exact BrownianReflection.killed_endpoint_gaussian_tails _ _
      coordinate_isBrownian_standardWienerPathLaw T hT x y hx hy
  apply Measure.ext_of_Ici
  intro y
  by_cases hy : 0 ≤ y
  · exact hTail y hy
  have hy' : y ≤ 0 := le_of_not_ge hy
  have hK : K (Ici y) = K (Ici 0) := by
    change killedWienerEndpoint T x (Ici y) = killedWienerEndpoint T x (Ici 0)
    rw [killedWienerEndpoint_tail, killedWienerEndpoint_tail]
    congr 1
    ext B
    constructor
    · rintro ⟨h,_⟩
      exact ⟨h,h T le_rfl⟩
    · rintro ⟨h,h₀⟩
      exact ⟨h,hy'.trans h₀⟩
  have hR : R (Ici y) = R (Ici 0) := by
    change ((volume.restrict (Ici (0:ℝ))).withDensity (fun z => f z - g z)) (Ici y) =
      ((volume.restrict (Ici (0:ℝ))).withDensity (fun z => f z - g z)) (Ici 0)
    rw [withDensity_apply _ measurableSet_Ici, withDensity_apply _ measurableSet_Ici,
      Measure.restrict_restrict measurableSet_Ici, Measure.restrict_restrict measurableSet_Ici,
      Set.inter_eq_right.mpr (Ici_subset_Ici.mpr hy'), Set.inter_self]
  rw [hK, hR, hTail 0 le_rfl]

private theorem restricted_gaussianReal_add_killed (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x) :
    killedWienerEndpoint T x + (gaussianReal (-x) T).restrict (Ici 0) =
      (gaussianReal x T).restrict (Ici 0) := by
  have hR (a : ℝ) : (gaussianReal a T).restrict (Ici 0) =
      (volume.restrict (Ici 0)).withDensity (gaussianPDF a T) := by
    rw [gaussianReal_of_var_ne_zero _ hT.ne', restrict_withDensity measurableSet_Ici]
  rw [killedWienerEndpoint_eq_withDensity T hT x hx, hR (-x), hR x,
    ← withDensity_add_right _ (measurable_gaussianPDF (-x) T)]
  apply withDensity_congr_ae
  filter_upwards [ae_restrict_mem (μ := volume) (measurableSet_Ici (a := (0:ℝ)))] with z hz
  exact tsub_add_cancel_of_le (gaussianPDF_reflection_le T x z hx hz)

private theorem gaussian_positive_moment (ν : Measure ℝ) :
    (∫ r, r ∂ν.restrict (Ici 0)) = ∫ r, max r 0 ∂ν := by
  rw [← integral_indicator measurableSet_Ici]
  apply integral_congr_ae
  apply ae_of_all
  intro r
  by_cases hr : 0 ≤ r
  · rw [indicator_of_mem (show r ∈ Ici (0:ℝ) from hr)]
    exact (max_eq_left hr).symm
  · rw [indicator_of_notMem (show r ∉ Ici (0:ℝ) from hr)]
    exact (max_eq_right (le_of_not_ge hr)).symm

/-- The killed kernel preserves the first moment. In particular, weighting
it by terminal height divided by the positive starting height has total mass
one, as required by the BES(3) transform. -/
theorem integral_id_killedWienerEndpoint (T : ℝ≥0) (hT : 0 < T)
    (x : ℝ) (hx : 0 ≤ x) :
    (∫ r, r ∂killedWienerEndpoint T x) = x := by
  let K := killedWienerEndpoint T x
  let P := gaussianReal x T
  let Q := gaussianReal (-x) T
  have hSum : K + Q.restrict (Ici 0) = P.restrict (Ici 0) :=
    restricted_gaussianReal_add_killed T hT x hx
  have hKle : K ≤ P.restrict (Ici 0) := by
    rw [← hSum]
    exact Measure.le_add_right le_rfl
  have hP : Integrable (fun r : ℝ => r) P :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hQ : Integrable (fun r : ℝ => r) Q :=
    memLp_one_iff_integrable.mp (memLp_id_gaussianReal 1)
  have hK : Integrable (fun r : ℝ => r) K := hP.restrict.mono_measure hKle
  have hInt := integral_add_measure hK (hQ.restrict (s := Ici 0))
  rw [hSum, gaussian_positive_moment, gaussian_positive_moment] at hInt
  have hNegMap : P.map (fun r => -r) = Q := gaussianReal_map_neg
  have hNeg : (∫ r, max r 0 ∂Q) = ∫ r, max (-r) 0 ∂P := by
    rw [← hNegMap]
    exact integral_map (φ := fun r : ℝ => -r) measurable_neg.aemeasurable
      (f := fun r : ℝ => max r 0)
      ((continuous_id.max continuous_const).stronglyMeasurable.aestronglyMeasurable)
  rw [hNeg] at hInt
  have hAbs (r : ℝ) : |max r 0| ≤ |r| := by
    rcases le_total 0 r with hr | hr
    · rw [max_eq_left hr]
    · simp [max_eq_right hr]
  have hPosInt : Integrable (fun r : ℝ => max r 0) P :=
    hP.norm.mono' (by fun_prop) (ae_of_all _ fun r => by
      simpa only [Real.norm_eq_abs] using hAbs r)
  have hNegInt : Integrable (fun r : ℝ => max (-r) 0) P :=
    hP.norm.mono' (by fun_prop) (ae_of_all _ fun r => by
      simpa only [Real.norm_eq_abs, abs_neg] using hAbs (-r))
  change (∫ r, r ∂K) = x
  calc
    _ = (∫ r, max r 0 ∂P) - ∫ r, max (-r) 0 ∂P := by linarith only [hInt]
    _ = ∫ r, max r 0 - max (-r) 0 ∂P := (integral_sub hPosInt hNegInt).symm
    _ = ∫ r, r ∂P := by
      apply integral_congr_ae
      apply ae_of_all
      intro r
      rcases le_total 0 r with hr | hr
      · simp [max_eq_left hr, max_eq_right (neg_nonpos.mpr hr)]
      · simp [max_eq_right hr, max_eq_left (neg_nonneg.mpr hr)]
    _ = x := integral_id_gaussianReal

end WP.Probability.Wiener
