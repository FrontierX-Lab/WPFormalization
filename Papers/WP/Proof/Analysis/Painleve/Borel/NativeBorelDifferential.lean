import Papers.WP.Proof.Analysis.Painleve.Borel.SegmentConvolutionDerivative
import Papers.WP.Proof.Analysis.Painleve.Borel.SlitBorelContinuation

/-! The differential form of the true native Borel equation on the original
slit, for the same constructed analytic continuation. -/
noncomputable section
namespace WP.Analysis.PainleveBorel
open Set Filter Metric MeasureTheory
open scoped Topology
open WP.External.PainleveAnalytic

lemma slitBorelH_zero : slitBorelH 0 = 0 := by
  have h := slitBorelH_nativeVolterra_equation zero_mem_borelSlit
  simpa only [nativeVolterraRhs, segmentConvolution, zero_pow (by omega : 3 ≠ 0),
    zero_pow (by omega : 2 ≠ 0), zero_mul, mul_zero, add_zero] using h

lemma slitBorelH_convolution_hasDerivAt {p : ℂ} (hp : p ∈ borelSlit) :
    HasDerivAt (segmentConvolution slitBorelH slitBorelH)
      (segmentConvolution slitBorelH (deriv slitBorelH) p) p := by
  obtain ⟨K, _, hcv, h0, hpK, hsub⟩ := exists_compact_convex_path_neighborhood hp
  have ha := slitBorelH_analytic.mono (interior_subset.trans hsub)
  simpa only [slitBorelH_zero, mul_zero, zero_add] using
    segmentConvolution_hasDerivAt isOpen_interior hcv.interior h0 ha ha hpK

lemma slitBorelH_weightedPrimitive_hasDerivAt {p : ℂ} (hp : p ∈ borelSlit) :
    HasDerivAt (fun z => z ^ 2 *
      (∫ t : ℝ in 0..1, (t : ℂ) * slitBorelH ((t : ℂ) * z)))
      (p * slitBorelH p) p := by
  obtain ⟨K, _, hcv, h0, hpK, hsub⟩ := exists_compact_convex_path_neighborhood hp
  exact weightedSegmentPrimitive_hasDerivAt isOpen_interior hcv.interior h0
    (slitBorelH_analytic.mono (interior_subset.trans hsub)) hpK

/-- The coefficient `1/2` is retained after differentiating the quadratic
convolution. This is derived from native Eq.6, not the inconsistent printed
Eq.64. -/
theorem slitBorelH_regularSingular_equation {p : ℂ} (hp : p ∈ borelSlit) :
    (p ^ 2 - 1) * deriv slitBorelH p + p * slitBorelH p =
      (588 / 1875 : ℂ) * p ^ 2 +
        (1 / 2 : ℂ) * segmentConvolution slitBorelH (deriv slitBorelH) p := by
  have hH := (slitBorelH_analytic p hp).differentiableAt.hasDerivAt
  have hL := (((hasDerivAt_id p).pow 2).sub_const 1).mul hH
  have hR := ((((hasDerivAt_id p).pow 3).const_mul (196 / 1875 : ℂ)).add
    (slitBorelH_weightedPrimitive_hasDerivAt hp)).add
      ((slitBorelH_convolution_hasDerivAt hp).const_mul (1 / 2 : ℂ))
  have he : (fun z : ℂ => (z ^ 2 - 1) * slitBorelH z) =ᶠ[𝓝 p]
      (fun z => (196 / 1875 : ℂ) * z ^ 3 +
        z ^ 2 * (∫ t : ℝ in 0..1, (t : ℂ) * slitBorelH ((t : ℂ) * z)) +
        (1 / 2 : ℂ) * segmentConvolution slitBorelH slitBorelH z) := by
    filter_upwards [borelSlit_open.mem_nhds hp] with z hz
    rw [slitBorelH_nativeVolterra_equation hz]
    unfold nativeVolterraRhs
    rw [← mul_assoc, mul_inv_cancel₀ (slit_denominator_ne_zero hz), one_mul]
  have hd := hL.unique (hR.congr_of_eventuallyEq he)
  norm_num only [Nat.cast_ofNat, pow_one, mul_one, id_eq, Pi.pow_apply] at hd
  linear_combination hd

end WP.Analysis.PainleveBorel
