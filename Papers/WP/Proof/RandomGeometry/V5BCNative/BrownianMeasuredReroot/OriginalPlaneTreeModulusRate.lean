import Papers.WP.Proof.RandomGeometry.V5BCNative.BrownianMeasuredReroot.OriginalPlaneTreeTripleModulus

/-! Choice of scales. A Hölder exponent strictly below a quarter suffices
to absorb the logarithmic volume loss into any geometric rate above 1/2. -/

noncomputable section
set_option autoImplicit false
open MeasureTheory Filter Set
open scoped NNReal unitInterval Topology
namespace WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison

theorem choose_exponent {D : ℝ} (hD : 16 < D) :
    ∃ β : ℝ≥0, 0 < β ∧ 4 * β < 1 ∧ 2 < D ^ (β : ℝ) := by
  have hD' : 0 < D := by linarith
  have h : 2 < D ^ (1 / 4 : ℝ) := by
    have hp : (16 : ℝ) ^ (1 / 4 : ℝ) = 2 := by
      convert Real.pow_rpow_inv_natCast (show (0 : ℝ) ≤ 2 by norm_num)
        (show (4 : ℕ) ≠ 0 by decide) using 1; norm_num
    exact hp.symm.trans_lt (Real.rpow_lt_rpow (by norm_num) hD (by norm_num))
  have hl : Tendsto (fun t : ℝ => D ^ t) (𝓝[<] (1 / 4 : ℝ)) (𝓝 (D ^ (1 / 4 : ℝ))) :=
    (show Continuous (fun t : ℝ => D ^ t) by fun_prop (disch := exact hD'.ne')).continuousWithinAt
  obtain ⟨x, hx, hx₀, hx₁⟩ := ((hl.eventually (lt_mem_nhds h)).and
    (((lt_mem_nhds (show (0 : ℝ) < 1 / 4 by norm_num) : ∀ᶠ x : ℝ in 𝓝 (1 / 4), 0 < x).filter_mono
      nhdsWithin_le_nhds).and (eventually_mem_nhdsWithin (s := Iio (1 / 4 : ℝ))))).exists
  change x < 1 / 4 at hx₁
  refine ⟨⟨x, hx₀.le⟩, hx₀, ?_, hx⟩
  exact_mod_cast (show 4 * x < 1 by linarith)

theorem holder_scale {D : ℝ} (hD : 0 < D) {β K : ℝ≥0} (hp : 2 < D ^ (β : ℝ))
    {z : C(ℝ, ℝ)} (hZ : HolderOnWith K β z (Icc 0 1)) :
    ∀ᶠ j : ℕ in atTop, ∀ s t : I, |(s : ℝ) - t| ≤ 1 / D ^ j →
      |z s - z t| ≤ 1 / (32 * (2 : ℝ) ^ j) / 3 := by
  have ht := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (show 0 ≤ 2 / D ^ (β : ℝ) by positivity)
    (by rw [div_lt_one (by positivity)]; exact hp)).const_mul (96 * (K : ℝ))
  rw [mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  intro s t hst
  have h := hZ.dist_le s.property t.property
  rw [Real.dist_eq, Real.dist_eq] at h
  apply h.trans
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (abs_nonneg _) hst
    β.property) K.property).trans ?_
  rw [Real.div_rpow (by norm_num) (by positivity), Real.one_rpow, ← Real.rpow_natCast_mul hD.le,
    mul_comm (j : ℝ), Real.rpow_mul_natCast hD.le]
  change 96 * (K : ℝ) * (2 / D ^ (β : ℝ)) ^ j < 1 at hj
  rw [div_pow] at hj
  field_simp at hj ⊢
  exact le_trans (le_of_eq (by ring!)) hj.le

theorem volume_scale {a b : ℝ} (ha : 1 < a) (hb : a < 2 * b) :
    ∀ᶠ j : ℕ in atTop, 3 * (Boltzmann.ballVolume j / (1 / (16 * a) ^ j) + 1) *
      (1 / (32 * (2 : ℝ) ^ j)) ≤ b ^ j := by
  have hb' : 0 < b := by linarith
  have ha' : 0 < a := by linarith
  have hq : a / (2 * b) < 1 := (div_lt_one (by positivity)).mpr hb
  have hq' : 0 ≤ a / (2 * b) := by positivity
  have ht := ((tendsto_pow_const_mul_const_pow_of_abs_lt_one 1
    ((abs_of_nonneg hq').trans_lt hq)).add
    (tendsto_pow_atTop_nhds_zero_of_lt_one hq' hq)).const_mul 1171281
  rw [add_zero, mul_zero] at ht
  filter_upwards [ht.eventually (gt_mem_nhds zero_lt_one)] with j hj
  change 1171281 * ((j : ℝ) ^ 1 * (a / (2 * b)) ^ j + (a / (2 * b)) ^ j) < 1 at hj
  rw [pow_one, div_pow, mul_pow] at hj
  have he : (16 * a) ^ j = ((2 : ℝ) ^ j) ^ 4 * a ^ j := by
    rw [mul_pow, show (16 : ℝ) = 2 ^ 4 by norm_num, ← pow_mul, Nat.mul_comm, pow_mul]
  unfold Boltzmann.ballVolume
  rw [he]
  field_simp at hj ⊢
  have h1 := one_le_pow₀ ha.le (n := j)
  have h2 : 0 ≤ (j : ℝ) * a ^ j := by positivity
  linarith only [hj, h1, h2]

end WP.V5.Brownian.MeasuredReroot.PublishedQuadrangulation.LimitComparison
