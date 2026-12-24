import Papers.WP.Proof.Local.GenuineCutModuli.ActualOneHoledCoordinateIntegral

/-! Positive length coordinates in the three channels of the four-marked sphere.
We compute the extended masses before taking real values, retaining finiteness. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut

open Set MeasureTheory OneBoundary
open scoped ENNReal

/-- The measured physical seam, with the twist-period factor on the positive cone. -/
def fourMarkedChannelMass (x y : ℝ) : ℝ≥0∞ :=
  ∫⁻ t in {t : Fin 1 → ℝ | ∀ j, 0 < t j},
    ENNReal.ofReal (fourMarkedNormalizedGap x y (t 0)) *
      ∏ j : Fin 1, ENNReal.ofReal (t j)

/-- Each channel has finite mass, also when the distinguished boundary is a cusp. -/
theorem fourMarkedChannelMass_eq (x y : ℝ) (hx : 0 ≤ x) :
    fourMarkedChannelMass x y =
      ENNReal.ofReal (x ^ 2 / 6 + y ^ 2 / 2 + 2 * Real.pi ^ 2 / 3) := by
  have hm : Measurable (fun t : ℝ => t * fourMarkedNormalizedGap x y t) :=
    measurable_id.mul (fourMarkedNormalizedGap_measurable x y)
  have hn : 0 ≤ᵐ[volume.restrict (Ioi (0 : ℝ))]
      (fun t : ℝ => t * fourMarkedNormalizedGap x y t) := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    exact mul_nonneg ht.le (fourMarkedNormalizedGap_nonneg x y t hx)
  have hv : (fourMarkedChannelMass x y).toReal =
      x ^ 2 / 6 + y ^ 2 / 2 + 2 * Real.pi ^ 2 / 3 := by
    rw [← fourMarkedNormalizedGap_firstMoment,
      integral_eq_lintegral_of_nonneg_ae hn hm.aestronglyMeasurable]
    apply congrArg ENNReal.toReal
    unfold fourMarkedChannelMass
    simp only [Fin.prod_univ_one]
    rw [original_one_edge_positive_coordinate_lintegral
      (fun t => ENNReal.ofReal (fourMarkedNormalizedGap x y t) * ENNReal.ofReal t)]
    apply lintegral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
    rw [ENNReal.ofReal_mul ht.le, mul_comm]
  have hfin : fourMarkedChannelMass x y ≠ ⊤ := by
    intro h
    have hp : 0 < x ^ 2 / 6 + y ^ 2 / 2 + 2 * Real.pi ^ 2 / 3 := by positivity
    rw [h, ENNReal.toReal_top] at hv
    exact hp.ne hv
  rw [← hv, ENNReal.ofReal_toReal hfin]

/-- All three positive length integrals add with their original multiplicities. -/
theorem fourMarkedChannelMass_sum (L : Fin 4 → ℝ) (hL : 0 ≤ L 0) :
    (∑ i : Fin 3, fourMarkedChannelMass (L 0) (L i.succ)) =
      ENNReal.ofReal (2 * Real.pi ^ 2 + ∑ j, L j ^ 2 / 2) := by
  simp_rw [fun y => fourMarkedChannelMass_eq _ y hL]
  rw [← ENNReal.ofReal_sum_of_nonneg (by intros; positivity)]
  apply congrArg ENNReal.ofReal
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

end WP.V5.GenuineChildCut
