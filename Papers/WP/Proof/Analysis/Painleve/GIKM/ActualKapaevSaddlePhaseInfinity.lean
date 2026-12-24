import Papers.WP.Proof.Analysis.Painleve.GIKM.ActualKapaevSaddleContour

/-! The original shifted saddle phase matches the original infinity
phase with its exact first correction on the positive spectral ray. -/

noncomputable section
set_option autoImplicit false

namespace WP.Analysis.PainleveKapaevSaddleActual

open Complex Filter Set
open PainleveInfinityActual PainlevePhaseInverseActual
open scoped Topology

/-- Factoring in the two actual branch roots shows cancellation through
the second power of their difference before any estimate is used. -/
theorem kapaevG_sub_infinityTheta_factored (a : ℝ) (lam : ℂ) :
    let t := branchRoot lam
    let d := branchRoot (lam + 2 * a) - t
    kapaevG a lam - infinityTheta (-6 * (a : ℂ) ^ 2) lam =
      -d ^ 3 * (4 * t ^ 2 + (9 / 2 : ℂ) * t * d + (6 / 5 : ℂ) * d ^ 2) := by
  let t := branchRoot lam
  let u := branchRoot (lam + 2 * a)
  have he : u ^ 2 - t ^ 2 = 2 * (a : ℂ) := by
    rw [show u ^ 2 = lam + 2 * a from branchRoot_sq _, show t ^ 2 = lam from branchRoot_sq _]
    ring
  have ha : (a : ℂ) = (u ^ 2 - t ^ 2) / 2 := by rw [he]; ring
  rw [kapaevG_root_form, infinityTheta_root_form]
  change (4 / 5 : ℂ) * u ^ 5 - 4 * (a : ℂ) * u ^ 3 -
      ((4 / 5 : ℂ) * t ^ 5 + (-6 * (a : ℂ) ^ 2) * t) =
    -(u-t) ^ 3 * (4 * t ^ 2 + (9 / 2 : ℂ) * t * (u-t) + (6 / 5 : ℂ) * (u-t) ^ 2)
  rw [ha]
  ring

private lemma saddleRay_branchRoot (a : ℝ) (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    branchRoot ((t : ℂ) ^ 2 + 2 * (a : ℂ)) = (Real.sqrt (t ^ 2 + 2 * a) : ℂ) := by
  have h : 0 < t ^ 2 + 2 * a := add_pos_of_pos_of_nonneg (sq_pos_of_pos ht) (by positivity)
  have hs : (Real.sqrt (t ^ 2 + 2 * a) : ℂ) ^ 2 = (t : ℂ) ^ 2 + 2 * (a : ℂ) := by
    exact_mod_cast Real.sq_sqrt h.le
  rw [← hs]
  apply branchRoot_square_of_re_pos
  simpa only [ofReal_re] using Real.sqrt_pos.mpr h

private lemma squareRoot_shift_product (a : ℝ) (ha : 0 ≤ a) {t : ℝ} (ht : 0 < t) :
    t * (Real.sqrt (t ^ 2 + 2 * a) - t) =
      2 * a / (Real.sqrt (1 + 2 * a / t ^ 2) + 1) := by
  let u := Real.sqrt (t ^ 2 + 2 * a)
  let v := Real.sqrt (1 + 2 * a / t ^ 2)
  have hu : 0 ≤ u := Real.sqrt_nonneg _
  have hv : 0 ≤ v := Real.sqrt_nonneg _
  have hut : u + t ≠ 0 := (add_pos_of_nonneg_of_pos hu ht).ne'
  have hv₁ : v + 1 ≠ 0 := (add_pos_of_nonneg_of_pos hv zero_lt_one).ne'
  have hu2 : u ^ 2 = t ^ 2 + 2 * a := Real.sq_sqrt (by positivity)
  have hv2 : v ^ 2 = 1 + 2 * a / t ^ 2 := Real.sq_sqrt (by positivity)
  have hprod : (t * v) ^ 2 = u ^ 2 := by
    rw [mul_pow, hv2, hu2]
    field_simp
  have huEq : t * v = u := (sq_eq_sq₀ (mul_nonneg ht.le hv) hu).mp hprod
  have hdiff : (u - t) * (u + t) = 2 * a := by linear_combination hu2
  change t * (u - t) = 2 * a / (v + 1)
  apply (eq_div_iff hv₁).mpr
  calc
    _ = (u - t) * (t * v + t) := by ring
    _ = _ := by rw [huEq, hdiff]

/-- The exact first inverse-square-root correction of the original
saddle phase at spectral infinity. -/
theorem kapaevG_positive_ray_first_correction (a : ℝ) (ha : 0 ≤ a) :
    Tendsto (fun t : ℝ => (t : ℂ) *
      (kapaevG a ((t : ℂ) ^ 2) - infinityTheta (-6 * (a : ℂ) ^ 2) ((t : ℂ) ^ 2)))
      atTop (𝓝 (-4 * (a : ℂ) ^ 3)) := by
  let d (t : ℝ) := Real.sqrt (t ^ 2 + 2 * a) - t
  have htInv : Tendsto (fun t : ℝ => t⁻¹) atTop (𝓝 0) := tendsto_inv_atTop_zero
  have hv : Tendsto (fun t : ℝ => 2 * a / t ^ 2) atTop (𝓝 0) := by
    have h := ((htInv.pow 2).const_mul (2 * a))
    simpa only [← inv_pow, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, div_eq_mul_inv] using h
  have hu : Tendsto (fun t : ℝ => Real.sqrt (1 + 2 * a / t ^ 2) + 1) atTop (𝓝 2) := by
    have hh := Real.continuous_sqrt.continuousAt.tendsto.comp (hv.const_add 1)
    have h := hh.add_const 1
    convert h using 1 <;> norm_num [Function.comp_def]
  have htd : Tendsto (fun t => t * d t) atTop (𝓝 a) := by
    have h := (tendsto_const_nhds : Tendsto (fun _ : ℝ => 2 * a) atTop (𝓝 (2 * a))).div hu
      (by norm_num)
    have h' : Tendsto (fun t => 2 * a / (Real.sqrt (1 + 2 * a / t ^ 2) + 1)) atTop (𝓝 a) := by
      convert h using 1
      ring
    apply h'.congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    exact (squareRoot_shift_product a ha ht).symm
  have hdt : Tendsto (fun t => d t / t) atTop (𝓝 0) := by
    have h := htd.mul (htInv.pow 2)
    apply (show Tendsto (fun t => (t * d t) * t⁻¹ ^ 2) atTop (𝓝 0) by
      simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero] using h).congr'
    filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
    field_simp
  have hF : Tendsto (fun t : ℝ => -(t * d t) ^ 3 *
      (4 + (9 / 2 : ℝ) * (d t / t) + (6 / 5 : ℝ) * (d t / t) ^ 2)) atTop (𝓝 (-4 * a ^ 3)) := by
    have hc := ((hdt.const_mul (9 / 2 : ℝ)).const_add 4).add ((hdt.pow 2).const_mul (6 / 5 : ℝ))
    have hh := ((htd.pow 3).neg).mul hc
    have he : -(a ^ 3) * 4 = -4 * a ^ 3 := by ring
    simpa only [zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, add_zero, he] using hh
  have h := Complex.continuous_ofReal.continuousAt.tendsto.comp hF
  rw [Complex.ofReal_mul, Complex.ofReal_neg, Complex.ofReal_pow] at h
  change Tendsto (fun t : ℝ => ((-(t * d t) ^ 3 *
    (4 + (9 / 2 : ℝ) * (d t / t) + (6 / 5 : ℝ) * (d t / t) ^ 2) : ℝ) : ℂ))
    atTop (𝓝 (-4 * (a : ℂ) ^ 3)) at h
  apply h.congr'
  filter_upwards [eventually_gt_atTop (0 : ℝ)] with t ht
  rw [kapaevG_sub_infinityTheta_factored, saddleRay_branchRoot a ha ht,
    branchRoot_square_of_re_pos (show 0 < (t : ℂ).re from ofReal_re t ▸ ht)]
  have htc : (t : ℂ) ≠ 0 := ofReal_ne_zero.mpr ht.ne'
  unfold d
  push_cast
  field_simp [htc]

end WP.Analysis.PainleveKapaevSaddleActual
