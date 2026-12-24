import Papers.WP.Proof.Analysis.InverseSqrtCircle
import Papers.WP.Proof.Analysis.DarbouxCoefficient

/-! Circle coefficient bounds for a function with one boundary pole. -/

noncomputable section
open Set Filter MeasureTheory
open scoped Topology
namespace WP.Analysis

def circleGap (q θ : ℝ) : ℝ :=
  ‖(1 : ℂ) - (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)‖

private lemma circleGap_radial_lower (q θ : ℝ) (hq : 0 ≤ q) : 1 - q ≤ circleGap q θ := by
  have h := Complex.re_le_norm ((1 : ℂ) - (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I))
  have hr : ((1 : ℂ) - (q : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)).re = 1 - q * Real.cos θ := by
    simp [Complex.exp_mul_I, Complex.mul_re, Complex.cos_ofReal_re, Complex.sin_ofReal_re]
  rw [hr] at h
  exact (sub_le_sub_left (mul_le_of_le_one_right hq (Real.cos_le_one θ)) 1).trans h

private lemma circleGap_angle_lower (q θ : ℝ) (hq : 1 / 2 ≤ q)
    (hθ : |θ| ≤ Real.pi) : |θ| / Real.pi ≤ circleGap q θ := by
  have h := circle_gap_norm_angle_lower q |θ| hq (abs_nonneg _) hθ
  have hs : (circleGap q |θ|) ^ 2 = (circleGap q θ) ^ 2 := by
    unfold circleGap
    rw [circle_gap_norm_sq, circle_gap_norm_sq, Real.cos_abs]
  have he : circleGap q |θ| = circleGap q θ :=
    (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hs
  exact he ▸ h

private lemma circleGap_rpow_integral_uniform (q : ℝ) (hq : 1 / 2 ≤ q) (hqlt : q < 1) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi, (circleGap q θ) ^ (-3 / 4 : ℝ)) ≤ 8 * Real.pi := by
  let f : ℝ → ℝ := fun θ => (circleGap q θ) ^ (-3 / 4 : ℝ)
  have hqp : 0 ≤ q := by linarith
  have hf : Continuous f := by
    apply Continuous.rpow_const (by unfold circleGap; fun_prop)
    intro θ
    exact Or.inl ((sub_pos.mpr hqlt).trans_le (circleGap_radial_lower q θ hqp)).ne'
  have heven : Function.Even f := by
    intro θ
    change (circleGap q (-θ)) ^ (-3 / 4 : ℝ) = _
    have hsq : (circleGap q (-θ)) ^ 2 = (circleGap q θ) ^ 2 := by
      unfold circleGap
      rw [circle_gap_norm_sq, circle_gap_norm_sq, Real.cos_neg]
    have he : circleGap q (-θ) = circleGap q θ :=
      (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq
    rw [he]
  have hi : IntervalIntegrable f volume 0 Real.pi := hf.intervalIntegrable _ _
  let F : ℝ → ℝ := fun θ => Real.pi ^ (3 / 4 : ℝ) * θ ^ (-3 / 4 : ℝ)
  have hI : IntervalIntegrable F volume 0 Real.pi :=
    (intervalIntegral.intervalIntegrable_rpow' (by norm_num : (-1 : ℝ) < -3 / 4)).const_mul _
  have hhalf : (∫ θ in (0 : ℝ)..Real.pi, f θ) ≤ 4 * Real.pi := by
    refine (intervalIntegral.integral_mono_on_of_le_Ioo Real.pi_pos.le hi hI ?_).trans_eq ?_
    · intro θ hθ
      have hlo := circleGap_angle_lower q θ hq (by rw [abs_of_pos hθ.1]; exact hθ.2.le)
      rw [abs_of_pos hθ.1] at hlo
      have hπ := Real.pi_pos.le
      have hpos : 0 < θ / Real.pi := div_pos hθ.1 Real.pi_pos
      calc
        f θ ≤ (θ / Real.pi) ^ (-3 / 4 : ℝ) :=
          Real.rpow_le_rpow_of_nonpos hpos hlo (by norm_num)
        _ = F θ := by
          change (θ / Real.pi) ^ (-3 / 4 : ℝ) = _
          dsimp [F]
          rw [Real.div_rpow hθ.1.le hπ, show (-3 / 4 : ℝ) = -(3 / 4) by ring]
          rw [Real.rpow_neg hπ]
          field_simp [Real.rpow_pos_of_pos Real.pi_pos]
    · unfold F
      rw [intervalIntegral.integral_const_mul, integral_rpow (Or.inl (by norm_num : (-1 : ℝ) < -3 / 4))]
      have hu : (-3 / 4 : ℝ) + 1 = 1 / 4 := by ring
      rw [hu, Real.zero_rpow (by norm_num : (1 / 4 : ℝ) ≠ 0), sub_zero]
      calc
        _ = 4 * (Real.pi ^ (3 / 4 : ℝ) * Real.pi ^ (1 / 4 : ℝ)) := by ring
        _ = _ := by rw [← Real.rpow_add Real.pi_pos, show (3 / 4 : ℝ) + 1 / 4 = 1 by ring,
          Real.rpow_one]
  have hneg : (∫ θ in (-Real.pi)..(0 : ℝ), f θ) = ∫ θ in (0 : ℝ)..Real.pi, f θ := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi)
    have heq : (fun θ => f (-θ)) = f := funext heven
    simpa only [neg_zero, heq] using h.symm
  change (∫ θ in (-Real.pi)..Real.pi, f θ) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-Real.pi) 0) hi,
    hneg]
  linarith

/-- A (3/4)-power of the gap is uniformly integrable in the angular
variable. The remaining pole is estimated by the radial gap. -/
theorem circleGap_pole_integral_bound (q α : ℝ) (hq : 1 / 2 ≤ q) (hqlt : q < 1)
    (hα : 3 / 4 ≤ α) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi, (circleGap q θ) ^ (-α)) ≤
      8 * Real.pi * (1 - q) ^ (3 / 4 - α) := by
  have hqp : 0 ≤ q := by linarith
  have hδ : 0 < 1 - q := sub_pos.mpr hqlt
  have hpos (θ : ℝ) : 0 < circleGap q θ := hδ.trans_le (circleGap_radial_lower q θ hqp)
  have hg : Continuous (circleGap q) := by unfold circleGap; fun_prop
  have hi (s : ℝ) : IntervalIntegrable (fun θ => circleGap q θ ^ s) volume (-Real.pi) Real.pi :=
    (Continuous.rpow_const hg (fun θ => Or.inl (hpos θ).ne')).intervalIntegrable _ _
  have hcoeff : 0 ≤ (1 - q) ^ (3 / 4 - α) := Real.rpow_nonneg hδ.le _
  calc
    _ ≤ ∫ θ : ℝ in (-Real.pi)..Real.pi,
      (1 - q) ^ (3 / 4 - α) * (circleGap q θ) ^ (-3 / 4 : ℝ) := by
      apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos]) (hi (-α))
        ((hi _).const_mul _)
      intro θ _
      rw [show -α = (3 / 4 - α) + (-3 / 4) by ring, Real.rpow_add (hpos θ)]
      exact mul_le_mul_of_nonneg_right
        (Real.rpow_le_rpow_of_nonpos hδ (circleGap_radial_lower q θ hqp) (sub_nonpos.mpr hα))
        (Real.rpow_nonneg (norm_nonneg _) _)
    _ ≤ _ := by
      rw [intervalIntegral.integral_const_mul, mul_comm (8 * Real.pi)]
      exact mul_le_mul_of_nonneg_left (circleGap_rpow_integral_uniform q hq hqlt) hcoeff

/-- Integrating the radial and angular gaps together preserves the full
one-power gain for any pole order greater than one. -/
theorem circleGap_pole_integral_sharp (q α : ℝ) (hq : 1 / 2 ≤ q) (hqlt : q < 1)
    (hα : 1 < α) :
    (∫ θ : ℝ in (-Real.pi)..Real.pi, (circleGap q θ) ^ (-α)) ≤
      (2 * Real.pi) * (2 ^ α / (α - 1)) * (1 - q) ^ (1 - α) := by
  let δ := 1 - q
  have hδ : 0 < δ := sub_pos.mpr hqlt
  have hq₀ : 0 ≤ q := by linarith
  let f : ℝ → ℝ := fun θ => circleGap q θ ^ (-α)
  have hf : Continuous f := Continuous.rpow_const (by unfold circleGap; fun_prop)
    (fun θ => Or.inl (hδ.trans_le (circleGap_radial_lower q θ hq₀)).ne')
  have heven : Function.Even f := by
    intro θ
    have hsq : (circleGap q (-θ)) ^ 2 = (circleGap q θ) ^ 2 := by
      unfold circleGap
      rw [circle_gap_norm_sq, circle_gap_norm_sq, Real.cos_neg]
    exact congrArg (fun x : ℝ => x ^ (-α))
      ((sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp hsq)
  let F : ℝ → ℝ := fun θ => 2 ^ α * (δ + θ / Real.pi) ^ (-α)
  have hF : ContinuousOn F (Icc (0 : ℝ) Real.pi) := by
    apply continuousOn_const.mul
    apply ContinuousOn.rpow_const (by fun_prop)
    intro θ hθ
    exact Or.inl (add_pos_of_pos_of_nonneg hδ (div_nonneg hθ.1 Real.pi_pos.le)).ne'
  have hcomp : (∫ θ in (0:ℝ)..Real.pi, f θ) ≤ (∫ θ in (0:ℝ)..Real.pi, F θ) := by
    apply intervalIntegral.integral_mono_on Real.pi_pos.le (hf.intervalIntegrable _ _)
      (hF.intervalIntegrable_of_Icc Real.pi_pos.le)
    intro θ hθ
    have hr := circleGap_radial_lower q θ hq₀
    have ha := circleGap_angle_lower q θ hq (by simpa only [abs_of_nonneg hθ.1] using hθ.2)
    rw [abs_of_nonneg hθ.1] at ha
    have hs : 0 < δ + θ / Real.pi := add_pos_of_pos_of_nonneg hδ (div_nonneg hθ.1 Real.pi_pos.le)
    have hb : (δ + θ / Real.pi) / 2 ≤ circleGap q θ := by dsimp [δ] at *; linarith
    calc
      f θ ≤ ((δ + θ / Real.pi) / 2) ^ (-α) :=
        Real.rpow_le_rpow_of_nonpos (half_pos hs) hb (by linarith)
      _ = F θ := by
        dsimp [F]
        rw [Real.div_rpow hs.le (by norm_num), Real.rpow_neg (by norm_num : (0 : ℝ) ≤ 2),
          div_inv_eq_mul, mul_comm]
  have hstd : (∫ t : ℝ in δ..(δ+1), t ^ (-α)) ≤ δ ^ (1-α) / (α-1) := by
    have hmem : (0 : ℝ) ∉ uIcc δ (δ+1) := by
      rw [uIcc_of_le (by linarith)]
      exact fun hh => hδ.not_ge hh.1
    rw [integral_rpow (Or.inr ⟨by linarith, hmem⟩), show -α + 1 = 1-α by ring,
      show (1 - α : ℝ) = -(α-1) by ring, div_neg, ← neg_div, neg_sub]
    apply div_le_div_of_nonneg_right _ (by linarith)
    exact sub_le_self _ (Real.rpow_nonneg (by linarith) _)
  have hFintegral : (∫ θ in (0:ℝ)..Real.pi, F θ) ≤
      2 ^ α * Real.pi * (δ ^ (1-α) / (α-1)) := by
    dsimp [F]
    have h := intervalIntegral.integral_comp_add_div (fun t : ℝ => t ^ (-α))
      (a := 0) (b := Real.pi) Real.pi_ne_zero δ
    rw [intervalIntegral.integral_const_mul, h, smul_eq_mul, zero_div, add_zero,
      div_self Real.pi_ne_zero, ← mul_assoc]
    exact mul_le_mul_of_nonneg_left hstd (by positivity)
  have hneg : (∫ θ in (-Real.pi)..(0:ℝ), f θ) = ∫ θ in (0:ℝ)..Real.pi, f θ := by
    have h := intervalIntegral.integral_comp_neg (f := f) (a := 0) (b := Real.pi)
    simpa only [neg_zero, show (fun θ => f (-θ)) = f from funext heven] using h.symm
  change (∫ θ in (-Real.pi)..Real.pi, f θ) ≤ _
  rw [← intervalIntegral.integral_add_adjacent_intervals (hf.intervalIntegrable (-Real.pi) 0)
      (hf.intervalIntegrable 0 Real.pi), hneg]
  calc
    _ ≤ 2 * (2 ^ α * Real.pi * (δ ^ (1-α) / (α-1))) := by
      linarith only [hcomp.trans hFintegral]
    _ = _ := by dsimp [δ]; ring

/-- Cauchy's coefficient bound at radius (R(1-1/(n+2))). The exponent
comes from integrating the angular singularity instead of taking its supremum. -/
private theorem poleRemainder_coefficient_bound_of_circle (f : ℂ → ℂ) (R C α γ K : ℝ)
    (hR : 0 < R) (hC : 0 < C) (hγ : 0 ≤ γ) (hK : 0 ≤ K)
    (hangular : ∀ q : ℝ, 1 / 2 ≤ q → q < 1 →
      (∫ θ : ℝ in (-Real.pi)..Real.pi, (circleGap q θ) ^ (-α)) ≤
        (2 * Real.pi) * K * (1 - q) ^ (-γ))
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hbound : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ C * (1 + ‖1 - z / (R : ℂ)‖ ^ (-α))) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff f n| * R ^ n ≤ D * ((n : ℝ) + 2) ^ γ := by
  refine ⟨(1 + K) * C * Real.exp 1, by positivity, ?_⟩
  intro n
  let q : ℝ := 1 - 1 / ((n : ℝ) + 2)
  let r : ℝ := R * q
  let E : ℝ := ((n : ℝ) + 2) ^ γ
  have hq : 1 / 2 ≤ q := by
    dsimp [q]
    have h := (one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 2)
      (show (2 : ℝ) ≤ (n : ℝ) + 2 by linarith [Nat.cast_nonneg (α := ℝ) n]))
    linarith
  have hq0 : 0 < q := by linarith
  have hqlt : q < 1 := by dsimp [q]; linarith [one_div_pos.mpr (show (0 : ℝ) < n + 2 by positivity)]
  have hr : 0 < r := mul_pos hR hq0
  have hrl : r < R := mul_lt_of_lt_one_right hR hqlt
  have hE : 1 ≤ E := Real.one_le_rpow (by linarith [Nat.cast_nonneg (α := ℝ) n]) hγ
  have he : (1 - q) ^ (-γ) = E := by
    have hδ : 1 - q = (((n : ℝ) + 2))⁻¹ := by dsimp [q]; ring
    rw [hδ, Real.inv_rpow (by positivity), Real.rpow_neg (by positivity), inv_inv]
  let z : ℝ → ℂ := fun θ => (r : ℂ) * Complex.exp ((θ : ℂ) * Complex.I)
  have hz (θ : ℝ) : ‖z θ‖ < R := by
    simpa [z, norm_mul, abs_of_pos hr, Complex.norm_exp_ofReal_mul_I] using hrl
  have hg (θ : ℝ) : ‖1 - z θ / (R : ℂ)‖ = circleGap q θ := by
    unfold circleGap z
    congr 2
    dsimp [r]
    push_cast
    field_simp [hR.ne']
  have hcont : Continuous (fun θ => ‖f (z θ)‖) := by
    apply continuous_iff_continuousAt.mpr
    intro θ
    exact ((hf (z θ) (by simpa using hz θ)).continuousAt.comp
      (by dsimp [z]; fun_prop : ContinuousAt z θ)).norm
  have hδ (θ : ℝ) : 0 < circleGap q θ :=
    (sub_pos.mpr hqlt).trans_le (circleGap_radial_lower q θ hq0.le)
  have hgc : Continuous (fun θ => circleGap q θ ^ (-α)) :=
    Continuous.rpow_const (by unfold circleGap; fun_prop) (fun θ => Or.inl (hδ θ).ne')
  have hint : (∫ θ : ℝ in (-Real.pi)..Real.pi, ‖f (z θ)‖) ≤
      (2 * Real.pi) * ((1 + K) * C * E) := by
    calc
      _ ≤ ∫ θ : ℝ in (-Real.pi)..Real.pi, C * (1 + circleGap q θ ^ (-α)) := by
        apply intervalIntegral.integral_mono_on (by linarith [Real.pi_pos])
          (hcont.intervalIntegrable _ _)
          ((continuous_const.mul (continuous_const.add hgc)).intervalIntegrable _ _)
        intro θ _
        change ‖f (z θ)‖ ≤ C * (1 + circleGap q θ ^ (-α))
        rw [← hg]
        exact hbound _ (hz θ)
      _ ≤ _ := by
        rw [intervalIntegral.integral_const_mul,
          intervalIntegral.integral_add intervalIntegrable_const (hgc.intervalIntegrable _ _),
          intervalIntegral.integral_const]
        simp only [smul_eq_mul, mul_one, sub_neg_eq_add]
        have hh := hangular q hq hqlt
        rw [he] at hh
        have hh' := mul_le_mul_of_nonneg_left hh hC.le
        nlinarith [mul_nonneg (mul_nonneg Real.pi_pos.le hC.le) (sub_nonneg.mpr hE)]
  have hpos := PositiveConvolution.realCoeff_circle_integral_bound f R r hr hrl hf n
  have hneg := PositiveConvolution.realCoeff_circle_integral_bound (fun z => -f z) R r hr hrl
    (fun w hw => (hf w hw).neg) n
  simp only [realCoeff_negative_exact, norm_neg] at hneg
  have hpiece : |realCoeff f n| * r ^ n ≤ (2 * Real.pi)⁻¹ *
      (∫ θ : ℝ in (-Real.pi)..Real.pi, ‖f (z θ)‖) := by
    rw [← abs_of_nonneg (pow_nonneg hr.le n), ← abs_mul, abs_le]
    exact ⟨by linarith only [hneg], hpos⟩
  have hsmall : |realCoeff f n| * r ^ n ≤ (1 + K) * C * E := by
    refine hpiece.trans ?_
    calc
      _ ≤ (2 * Real.pi)⁻¹ * ((2 * Real.pi) * ((1 + K) * C * E)) :=
        mul_le_mul_of_nonneg_left hint (by positivity)
      _ = _ := by field_simp [Real.pi_ne_zero]
  have hqinv : q⁻¹ = 1 / ((n : ℝ) + 1) + 1 := by
    have hqeq : q = ((n : ℝ) + 1) / ((n : ℝ) + 2) := by
      dsimp [q]
      field_simp
      ring
    rw [hqeq, inv_div]
    have hn : ((n : ℝ) + 1) ≠ 0 := by positivity
    calc
      _ = ((n : ℝ) + 1 + 1) / ((n : ℝ) + 1) := by congr 1; ring
      _ = _ := by rw [add_div, div_self hn, add_comm]
  have hqpower : q⁻¹ ^ n ≤ Real.exp 1 := by
    rw [hqinv]
    calc
      _ ≤ (Real.exp (1 / ((n : ℝ) + 1))) ^ n :=
        pow_le_pow_left₀ (by positivity) (Real.add_one_le_exp _) n
      _ = Real.exp (1 / ((n : ℝ) + 1) * (n : ℝ)) := by rw [← Real.exp_nat_mul]; ring_nf
      _ ≤ _ := Real.exp_le_exp.mpr (by
        rw [div_mul_eq_mul_div, one_mul]
        exact (div_le_one (by positivity)).mpr (by linarith))
  have heq : R ^ n = r ^ n * q⁻¹ ^ n := by
    dsimp [r]
    rw [mul_pow, inv_pow, mul_assoc, mul_inv_cancel₀ (pow_ne_zero _ hq0.ne'), mul_one]
  change |realCoeff f n| * R ^ n ≤ (1 + K) * C * Real.exp 1 * E
  rw [heq, ← mul_assoc]
  exact (mul_le_mul hsmall hqpower (by positivity) (by positivity)).trans_eq (by ring)

/-- Cauchy's coefficient bound at radius (R(1-1/(n+2))). The exponent
comes from integrating the angular singularity instead of taking its supremum. -/
theorem poleRemainder_coefficient_bound (f : ℂ → ℂ) (R C α : ℝ)
    (hR : 0 < R) (hC : 0 < C) (hα : 3 / 4 ≤ α)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hbound : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ C * (1 + ‖1 - z / (R : ℂ)‖ ^ (-α))) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff f n| * R ^ n ≤ D * ((n : ℝ) + 2) ^ (α - 3 / 4) := by
  apply poleRemainder_coefficient_bound_of_circle f R C α (α - 3 / 4) 4
    hR hC (sub_nonneg.mpr hα) (by norm_num) _ hf hbound
  intro q hq hqlt
  simpa only [show -(α - 3 / 4) = 3 / 4 - α by ring, show 2 * Real.pi * 4 = 8 * Real.pi by ring]
    using circleGap_pole_integral_bound q α hq hqlt hα

/-- Sharp Cauchy bound for an angularly integrable pole order above one. -/
theorem poleRemainder_coefficient_bound_sharp (f : ℂ → ℂ) (R C α : ℝ)
    (hR : 0 < R) (hC : 0 < C) (hα : 1 < α)
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 R))
    (hbound : ∀ z : ℂ, ‖z‖ < R → ‖f z‖ ≤ C * (1 + ‖1 - z / (R : ℂ)‖ ^ (-α))) :
    ∃ D : ℝ, 0 < D ∧ ∀ n : ℕ,
      |realCoeff f n| * R ^ n ≤ D * ((n : ℝ) + 2) ^ (α - 1) := by
  apply poleRemainder_coefficient_bound_of_circle f R C α (α - 1) (2 ^ α / (α - 1))
    hR hC (by linarith) (div_nonneg (Real.rpow_nonneg (by norm_num) _) (by linarith)) _ hf hbound
  intro q hq hqlt
  simpa only [show -(α - 1) = 1 - α by ring] using circleGap_pole_integral_sharp q α hq hqlt hα

end WP.Analysis
