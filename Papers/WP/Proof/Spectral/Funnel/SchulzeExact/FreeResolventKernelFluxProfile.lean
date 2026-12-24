import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Integrability.Basic
import Mathlib.MeasureTheory.Integral.Bochner.Set

/-! Rescaled Beta-cell convergence at the hyperbolic Green diagonal.
The limiting integrable density has an exact elementary primitive. -/

noncomputable section
set_option autoImplicit false

open Filter Function MeasureTheory Set
open scoped Topology

namespace WP.V5.Spectral.SchulzeExact

/-- The positive real diagonal flux profile after the substitution
`x = t * u` in the free hyperbolic kernel. -/
def freeKernelFluxProfile (s u : ℝ) : ℝ :=
  u ^ (s - 1) * (4 * u + 1) ^ (-s - 1)

private theorem freeKernelFluxProfile_nonneg (s : ℝ) {u : ℝ} (hu : 0 ≤ u) :
    0 ≤ freeKernelFluxProfile s u := by
  unfold freeKernelFluxProfile
  positivity

private theorem freeKernelFluxProfile_integrable (s : ℝ) (hs : 0 < s) :
    IntegrableOn (freeKernelFluxProfile s) (Ioi 0) := by
  have hNear : IntegrableOn (fun u : ℝ => u ^ (s - 1)) (Ioc 0 1) :=
    (intervalIntegrable_iff_integrableOn_Ioc_of_le (by norm_num : (0 : ℝ) ≤ 1)).mp
      (intervalIntegral.intervalIntegrable_rpow' (by linarith))
  have hFar := integrableOn_Ioi_rpow_of_lt (show (-2 : ℝ) < -1 by norm_num) (by norm_num : 0 < (1 : ℝ))
  have hMeas : Measurable (freeKernelFluxProfile s) := by
    unfold freeKernelFluxProfile
    fun_prop
  have h1 : IntegrableOn (freeKernelFluxProfile s) (Ioc 0 1) := by
    apply hNear.mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioc] with u hu
    have hu₀ : 0 < u := hu.1
    rw [Real.norm_eq_abs, abs_of_nonneg (freeKernelFluxProfile_nonneg s hu₀.le)]
    unfold freeKernelFluxProfile
    have h := Real.rpow_le_rpow_of_nonpos (by norm_num : (0 : ℝ) < 1)
      (show 1 ≤ 4 * u + 1 by linarith) (by linarith : -s - 1 ≤ 0)
    rw [Real.one_rpow] at h
    simpa only [mul_one] using mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu₀.le _)
  have h2 : IntegrableOn (freeKernelFluxProfile s) (Ioi 1) := by
    apply hFar.mono' hMeas.aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu₀ : 0 < u := zero_lt_one.trans hu
    rw [Real.norm_eq_abs, abs_of_nonneg (freeKernelFluxProfile_nonneg s hu₀.le)]
    unfold freeKernelFluxProfile
    have h := Real.rpow_le_rpow_of_nonpos hu₀
      (show u ≤ 4 * u + 1 by linarith) (by linarith : -s - 1 ≤ 0)
    calc
      _ ≤ u ^ (s - 1) * u ^ (-s - 1) :=
        mul_le_mul_of_nonneg_left h (Real.rpow_nonneg hu₀.le _)
      _ = u ^ (-2 : ℝ) := by rw [← Real.rpow_add hu₀]; congr 1; ring
  have hUnion : Ioc (0 : ℝ) 1 ∪ Ioi 1 = Ioi 0 := by
    ext u
    simp only [mem_union,mem_Ioc,mem_Ioi]
    constructor
    · rintro (h | h)
      · exact h.1
      · linarith
    · intro h
      rcases le_or_gt u 1 with hU | hU
      · exact Or.inl ⟨h,hU⟩
      · exact Or.inr hU
  rw [← hUnion]
  exact h1.union h2

/-- The rescaled Beta density converges dominated through t=0 on the
entire half-line, including its moving upper endpoint. -/
theorem free_kernel_flux_rescaled_integral_tendsto (s : ℝ) (hs : 1 < s) :
    Tendsto (fun t : ℝ => ∫ u in Ioi (0 : ℝ), ({u : ℝ | t * u < 1}).indicator
      (fun u => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) u)
      (𝓝[>] (0 : ℝ)) (𝓝 (∫ u in Ioi (0 : ℝ), freeKernelFluxProfile s u)) := by
  let μ : Measure ℝ := volume.restrict (Ioi 0)
  let F (t : ℝ) (u : ℝ) := ({u : ℝ | t * u < 1}).indicator
    (fun u => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) u
  have hI := freeKernelFluxProfile_integrable s (by linarith)
  refine tendsto_integral_filter_of_dominated_convergence (μ := μ) (F := F)
    (freeKernelFluxProfile s) ?_ ?_ hI ?_
  · exact Eventually.of_forall fun t => by
      have hS : MeasurableSet {u : ℝ | t * u < 1} :=
        (isOpen_lt (continuous_const.mul continuous_id) continuous_const).measurableSet
      have hm : Measurable (fun u : ℝ => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) := by
        unfold freeKernelFluxProfile
        fun_prop
      exact (hm.indicator hS).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t ht
    have ht₀ : 0 < t := ht
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hu₀ : 0 < u := hu
    by_cases h : t * u < 1
    · have hx : u ∈ {u : ℝ | t * u < 1} := h
      change ‖({u : ℝ | t * u < 1}).indicator _ u‖ ≤ _
      rw [indicator_of_mem hx, Real.norm_eq_abs, abs_of_nonneg]
      · have hPow : (1 - t * u) ^ (s - 1) ≤ 1 := by
          simpa only [Real.one_rpow] using Real.rpow_le_rpow (sub_nonneg.mpr h.le)
            (sub_le_self _ (mul_nonneg ht₀.le hu₀.le)) (by linarith : 0 ≤ s - 1)
        simpa only [mul_one] using mul_le_mul_of_nonneg_left hPow (freeKernelFluxProfile_nonneg s hu₀.le)
      · exact mul_nonneg (freeKernelFluxProfile_nonneg s hu₀.le) (Real.rpow_nonneg (sub_nonneg.mpr h.le) _)
    · have hx : u ∉ {u : ℝ | t * u < 1} := h
      change ‖({u : ℝ | t * u < 1}).indicator _ u‖ ≤ _
      rw [indicator_of_notMem hx,norm_zero]
      exact freeKernelFluxProfile_nonneg s hu₀.le
  · filter_upwards [ae_restrict_mem measurableSet_Ioi] with u hu
    have hLt : ∀ᶠ t : ℝ in 𝓝[>] (0 : ℝ), t * u < 1 :=
      (((continuous_id.mul continuous_const).continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds)
        (Iio_mem_nhds (by norm_num : (0 : ℝ) * u < 1))
    have hW : Tendsto (fun t : ℝ => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1))
        (𝓝[>] (0 : ℝ)) (𝓝 (freeKernelFluxProfile s u)) := by
      have hCont : Continuous (fun t : ℝ => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1)) :=
        continuous_const.mul ((continuous_const.sub (continuous_id.mul continuous_const)).rpow_const
          (fun _ => Or.inr (by linarith)))
      simpa only [zero_mul,sub_zero,Real.one_rpow,mul_one] using
        (hCont.continuousAt (x := 0)).tendsto.mono_left nhdsWithin_le_nhds
    apply hW.congr' _
    filter_upwards [hLt] with t ht
    exact (indicator_of_mem (show u ∈ {u : ℝ | t * u < 1} from ht)
      (fun u : ℝ => freeKernelFluxProfile s u * (1 - t * u) ^ (s - 1))).symm

end WP.V5.Spectral.SchulzeExact

namespace WP.V5.Spectral.SchulzeExact

private def fluxPrimitive (s u : ℝ) : ℝ :=
  (u / (4 * u + 1)) ^ s / s

private theorem fluxPrimitive_hasDerivAt (s u : ℝ) (hs : 0 < s) (hu : 0 < u) :
    HasDerivAt (fluxPrimitive s) (freeKernelFluxProfile s u) u := by
  have hDen : 0 < 4 * u + 1 := by positivity
  have hNum : 0 < u / (4 * u + 1) := div_pos hu hDen
  have hD : HasDerivAt (fun x : ℝ => 4 * x + 1) 4 u := by
    simpa only [id_eq,mul_one] using ((hasDerivAt_id u).const_mul (4 : ℝ)).add_const 1
  have hQ : HasDerivAt (fun x : ℝ => x / (4 * x + 1)) ((4 * u + 1) ^ 2)⁻¹ u := by
    have h := (hasDerivAt_id u).div hD hDen.ne'
    have hSimpl : (1 * (4 * u + 1) - id u * 4) / (4 * u + 1) ^ 2 =
        ((4 * u + 1) ^ 2)⁻¹ := by
      rw [one_mul,id_eq,show 4 * u + 1 - u * 4 = 1 by ring,one_div]
    change HasDerivAt (fun u : ℝ => u / (4 * u + 1))
      ((1 * (4 * u + 1) - id u * 4) / (4 * u + 1) ^ 2) u at h
    rw [hSimpl] at h
    exact h
  have h := ((Real.hasDerivAt_rpow_const (p := s) (Or.inl hNum.ne')).comp u hQ).div_const s
  have hRewrite : (s * (u / (4 * u + 1)) ^ (s - 1) * ((4 * u + 1) ^ 2)⁻¹) / s =
      freeKernelFluxProfile s u := by
    have hR : ((4 * u + 1) ^ 2)⁻¹ = (4 * u + 1) ^ (-2 : ℝ) := by
      rw [Real.rpow_neg hDen.le]
      norm_num
    rw [show (s * (u / (4 * u + 1)) ^ (s - 1) * ((4 * u + 1) ^ 2)⁻¹) / s =
        (u / (4 * u + 1)) ^ (s - 1) * ((4 * u + 1) ^ 2)⁻¹ by
          rw [mul_assoc, mul_div_cancel_left₀ _ hs.ne'],
      hR, Real.div_rpow hu.le hDen.le, div_eq_mul_inv, ← Real.rpow_neg hDen.le,
      mul_assoc, ← Real.rpow_add hDen]
    unfold freeKernelFluxProfile
    congr 1
    ring
  change HasDerivAt (fluxPrimitive s)
    ((s * (u / (4 * u + 1)) ^ (s - 1) * ((4 * u + 1) ^ 2)⁻¹) / s) u at h
  rw [hRewrite] at h
  exact h

/-- The total mass of the exact rescaled flux density is `4^(-s) / s`. -/
theorem free_kernel_flux_profile_integral (s : ℝ) (hs : 0 < s) :
    (∫ u in Ioi (0 : ℝ), freeKernelFluxProfile s u) = (4 : ℝ) ^ (-s) / s := by
  have hContQ : ContinuousAt (fun x : ℝ => x / (4 * x + 1)) 0 := by
    apply continuousAt_id.div
    · exact ((continuous_const.mul continuous_id).add continuous_const).continuousAt
    · norm_num
  have hCont : ContinuousAt (fluxPrimitive s) 0 :=
    (hContQ.rpow_const (Or.inr hs.le)).div_const _
  have hInv : Tendsto (fun u : ℝ => u⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hSum : Tendsto (fun u : ℝ => 4 + u⁻¹) atTop (𝓝 4) := by
    simpa only [add_zero] using tendsto_const_nhds.add hInv
  have hQ : Tendsto (fun u : ℝ => u / (4 * u + 1)) atTop (𝓝 ((4 : ℝ)⁻¹)) := by
    apply (hSum.inv₀ (by norm_num)).congr' _
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with u hu
    have hN : 4 * u + 1 ≠ 0 := by positivity
    have hM : 4 + u⁻¹ ≠ 0 := by positivity
    field_simp [hu.ne',hN,hM]
    <;> ring
  have hLim : Tendsto (fluxPrimitive s) atTop (𝓝 ((4 : ℝ) ^ (-s) / s)) := by
    change Tendsto (fun u : ℝ => (u / (4 * u + 1)) ^ s / s) atTop
      (𝓝 ((4 : ℝ) ^ (-s) / s))
    rw [Real.rpow_neg_eq_inv_rpow]
    exact (hQ.rpow_const (Or.inr hs.le)).div_const s
  have h := integral_Ioi_of_hasDerivAt_of_tendsto hCont.continuousWithinAt
    (fun u hu => fluxPrimitive_hasDerivAt s u hs hu)
    (freeKernelFluxProfile_integrable s hs) hLim
  simpa only [fluxPrimitive,zero_div,Real.zero_rpow hs.ne',sub_zero] using h

end WP.V5.Spectral.SchulzeExact
