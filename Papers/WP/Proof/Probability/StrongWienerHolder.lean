import Papers.WP.Proof.Probability.StandardWiener

/-! A stronger sample regularity estimate for the existing Wiener measure,
using its sixteenth Gaussian moment and the same continuous version. -/

noncomputable section

set_option autoImplicit false
set_option maxHeartbeats 1500000

open MeasureTheory Filter ProbabilityTheory
open scoped ENNReal NNReal Topology

namespace WP.Probability.Wiener

private theorem gaussian_sixteenth_moment (v : ℝ≥0) :
    ∫⁻ x : ℝ, ENNReal.ofReal |x| ^ (16 : ℕ) ∂gaussianReal 0 v =
      (Nat.doubleFactorial 15 : ℝ≥0∞) * (v : ℝ≥0∞) ^ (8 : ℕ) := by
  simp_rw [← fun x : ℝ => ENNReal.ofReal_pow (n := 16) (abs_nonneg x)]
  rw [← ofReal_integral_eq_lintegral_ofReal]
  · simp_rw [show (16 : ℕ) = 2 * 8 from rfl, pow_two_mul_abs]
    rw [← centralMoment_of_integral_id_eq_zero _ (by simp), ← NNReal.sq_sqrt v,
      centralMoment_fun_two_mul_gaussianReal]
    rw [ENNReal.ofReal_mul (pow_nonneg (NNReal.coe_nonneg _) _),
      ENNReal.ofReal_pow (NNReal.coe_nonneg _), ENNReal.ofReal_coe_nnreal,
      pow_mul, ← ENNReal.coe_pow, NNReal.sq_sqrt]
    norm_num [mul_comm]
  · simp_rw [← Real.norm_eq_abs]
    exact (IsGaussian.memLp_id _ _ (ENNReal.natCast_ne_top 16)).integrable_norm_pow'
  · exact ae_of_all _ fun _ => by positivity

private theorem standardWiener_kolmogorov16 :
    IsAEKolmogorovProcess (fun t (B : C(ℝ≥0, ℝ)) => B t)
      standardWienerPathLaw.toMeasure 16 8 (Nat.doubleFactorial 15 : ℝ≥0) := by
  apply IsKolmogorovProcess.IsAEKolmogorovProcess
  refine ⟨fun s t => ?_, fun s t => ?_, by norm_num, by norm_num⟩
  · rw [← BorelSpace.measurable_eq]
    exact (ContinuousMap.measurable_eval s).prodMk (ContinuousMap.measurable_eval t)
  · refine le_of_eq ?_
    simp only [ENNReal.rpow_ofNat, edist_dist, Real.dist_eq]
    rw [← edist_dist, edist_nndist]
    have hLaw := (coordinate_isBrownian_standardWienerPathLaw.toIsPreBrownianReal.hasLaw_sub s t).lintegral_comp
      (f := fun x : ℝ => ENNReal.ofReal |x| ^ (16 : ℕ)) (by fun_prop)
    simpa only [Pi.sub_apply, ENNReal.coe_natCast] using
      hLaw.trans (gaussian_sixteenth_moment (nndist s t))


/-- The native Wiener law has paths that are Hölder of exponent (3/8)
on every fixed compact time interval. -/
theorem ae_holder_three_eighths_standardWienerPathLaw (T : ℝ≥0) :
    ∀ᵐ B : C(ℝ≥0, ℝ) ∂standardWienerPathLaw.toMeasure,
      ∃ K : ℝ≥0, HolderOnWith K (3 / 8) B (Set.Icc 0 T) := by
  obtain ⟨n, hn⟩ := exists_nat_gt T
  let cover := isCoverWithBoundedCoveringNumber_Ico_nnreal
  let U : Set ℝ≥0 := Set.Ico 0 (n + 1)
  have hU : IsOpen U := cover.isOpen n
  obtain ⟨Y, _, hMod, hHolder⟩ := exists_modification_holder_aux (cover.hasBoundedCoveringNumber n)
    hU standardWiener_kolmogorov16 (cover.c_ne_top n) zero_lt_one (by norm_num)
    (hβ_pos := show (0 : ℝ≥0) < 3 / 8 by norm_num) (by norm_num)
  have hSame : ∀ᵐ B ∂standardWienerPathLaw.toMeasure, ∀ t ∈ U, edist (Y t B) (B t) = 0 := by
    apply indistinguishable_of_edist_modification_on hU
    · exact Eventually.of_forall fun B => (hHolder B).choose_spec.continuousOn (by norm_num)
    · exact Eventually.of_forall fun B => B.continuous.continuousOn
    · intro t ht
      filter_upwards [hMod t ht] with B hB
      rw [hB, edist_self]
  filter_upwards [hSame] with B hB
  obtain ⟨K, hK⟩ := hHolder B
  refine ⟨K, (hK.congr_edist ?_).mono (show Set.Icc 0 T ⊆ U from ?_)⟩
  · intro s t hs ht
    rw [edist_eq_zero.mp (hB s hs), edist_eq_zero.mp (hB t ht)]
  · intro t ht
    exact ⟨ht.1, ht.2.trans_lt (hn.trans (lt_add_one _))⟩

end WP.Probability.Wiener
