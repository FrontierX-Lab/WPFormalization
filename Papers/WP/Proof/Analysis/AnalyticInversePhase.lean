import Papers.WP.Proof.Analysis.CoefficientSubstitution
import Papers.WP.Proof.Analysis.LogOnePlusRemainder
import Papers.WP.Proof.Analysis.HarmonicFourier

/-! The quadratic phase and strict modulus bound for inverse coefficient extraction. -/

noncomputable section

open Filter
open scoped Topology

namespace WP.Analysis

/-- The centered phase has its exact quadratic coefficient at the positive
critical point. The analytic logarithm is taken locally at the value one. -/
theorem inverse_critical_phase_analytic {φ : ℂ → ℂ} {τ b v : ℝ}
    (hφ : AnalyticAt ℂ φ (τ : ℂ)) (hb : b ≠ 0)
    (hValue : φ (τ : ℂ) = (b : ℂ)) (hCritical : φ (τ : ℂ) = (τ : ℂ) * deriv φ τ)
    (hVariance : (τ : ℂ) ^ 2 * iteratedDeriv 2 φ τ / (b : ℂ) = (v : ℂ)) :
    ∃ R : ℂ → ℂ, AnalyticAt ℂ R 0 ∧ R 0 = -(v : ℂ) / 2 ∧
      ∀ᶠ t : ℝ in 𝓝 0,
        φ ((τ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
            ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
          Complex.exp ((t : ℂ) ^ 2 * R t) := by
  let F : ℂ → ℂ := fun z => φ ((τ : ℂ) + z)
  have hF : AnalyticAt ℂ F 0 := by
    have h : AnalyticAt ℂ φ ((τ : ℂ) + 0) := by rwa [add_zero]
    exact h.comp (analyticAt_const.add analyticAt_id)
  have hF0 : F 0 = (b : ℂ) := by simpa only [F, add_zero] using hValue
  have hF1 : deriv F 0 = deriv φ τ := by
    have hArg : HasDerivAt (fun z : ℂ => (τ : ℂ) + z) 1 0 := by
      simpa only [id_eq] using (hasDerivAt_id (0 : ℂ)).const_add (τ : ℂ)
    have hφ' : HasDerivAt φ (deriv φ τ) ((τ : ℂ) + 0) := by
      rw [add_zero]
      exact hφ.differentiableAt.hasDerivAt
    have h := hφ'.comp (0 : ℂ) hArg
    have hFun : (φ ∘ (fun z : ℂ => (τ : ℂ) + z)) = F := rfl
    rw [hFun] at h
    simpa only [mul_one] using h.deriv
  obtain ⟨D, hD, hDe⟩ := hF.exists_eventuallyEq_sum_add_pow_mul 2
  have hTaylor : F =ᶠ[𝓝 0] (fun z => (b : ℂ) + z * deriv φ τ + z ^ 2 * D z) := by
    filter_upwards [hDe] with z hz
    simpa only [Finset.sum_range_succ, Finset.sum_range_zero, zero_add,
      iteratedDeriv_zero, iteratedDeriv_one, Nat.factorial_one, Nat.factorial_zero,
      Nat.cast_one, div_one, smul_eq_mul, pow_zero, pow_one, mul_one, one_mul,
      mul_comm (deriv φ τ) z, hF0, hF1] using hz
  have hCoeff : WP.coeff F 2 = D 0 := by
    rw [coeff_congr_of_eventuallyEq _ _ hTaylor]
    have ha : AnalyticAt ℂ (fun z : ℂ => (b : ℂ) + z * deriv φ τ) 0 :=
      analyticAt_const.add (analyticAt_id.mul analyticAt_const)
    have he := congrArg (PowerSeries.coeff 2) (taylor_add ha ((analyticAt_id.pow 2).mul hD))
    simp only [taylor_coeff, map_add, Pi.mul_apply, Pi.pow_apply, id_eq] at he
    have hp : ((id : ℂ → ℂ) ^ 2 * D) = fun z : ℂ => z ^ 2 * D z := by
      funext z
      simp only [Pi.mul_apply, Pi.pow_apply, id_eq]
    rw [he, hp, coeff_id_pow_mul D hD 2 2]
    have hz : WP.coeff (fun z : ℂ => (b : ℂ) + z * deriv φ τ) 2 = 0 := by
      unfold WP.coeff
      rw [iteratedDeriv_fun_add (by fun_prop) (by fun_prop), iteratedDeriv_mul_const_field]
      simp [iteratedDeriv_fun_id_zero, iteratedDeriv_const]
    rw [hz, zero_add]
    simp [WP.coeff]
  have hD0 : D 0 = iteratedDeriv 2 φ τ / 2 := by
    rw [← hCoeff, WP.coeff, show F = (fun z : ℂ => (φ <| (τ : ℂ) + z)) from rfl,
      iteratedDeriv_comp_const_add]
    norm_num
  let E : ℂ → ℂ := fun z => Complex.exp (z * Complex.I)
  have hE : AnalyticAt ℂ E 0 := (analyticAt_id.mul analyticAt_const).cexp
  have hE0 : E 0 = 1 := by simp [E]
  have hE1 : deriv E 0 = Complex.I := by
    have he := ((hasDerivAt_id (0 : ℂ)).mul_const Complex.I).cexp
    simpa only [E, id_eq, zero_mul, Complex.exp_zero, one_mul, mul_one] using he.deriv
  let e := dslope E 0
  have he : AnalyticAt ℂ e 0 := by
    obtain ⟨p, hp⟩ := hE
    exact hp.has_fpower_series_dslope_fslope.analyticAt
  have he0 : e 0 = Complex.I := by simpa only [e, dslope_same] using hE1
  have hEf (z : ℂ) : E z = 1 + z * e z := by
    have h : z * e z = E z - 1 := by
      simpa only [e, sub_zero, smul_eq_mul, hE0] using sub_smul_dslope E 0 z
    linear_combination -h
  let U : ℂ → ℂ := fun z => (τ : ℂ) * (z * e z)
  have hU : AnalyticAt ℂ U 0 := analyticAt_const.mul (analyticAt_id.mul he)
  have hU0 : U 0 = 0 := by simp [U]
  have hDU : AnalyticAt ℂ (D ∘ U) 0 := by
    have h : AnalyticAt ℂ D (U 0) := by rwa [hU0]
    exact h.comp hU
  let Q : ℂ → ℂ := fun z => φ ((τ : ℂ) * E z) / ((b : ℂ) * E z)
  let T : ℂ → ℂ := fun z => ((τ : ℂ) * e z) ^ 2 * D (U z) / ((b : ℂ) * E z)
  have hbC : (b : ℂ) ≠ 0 := by exact_mod_cast hb
  have hT : AnalyticAt ℂ T 0 :=
    (((analyticAt_const.mul he).pow 2).mul hDU).div
      (analyticAt_const.mul hE) (by simpa only [hE0, mul_one] using hbC)
  have hT0 : T 0 = -(v : ℂ) / 2 := by
    simp only [T, he0, hU0, hD0, hE0, mul_one, mul_pow, Complex.I_sq]
    rw [← hVariance]
    ring
  have hFactor : Q =ᶠ[𝓝 0] (fun z => 1 + z ^ 2 * T z) := by
    have hUT : Tendsto U (𝓝 0) (𝓝 0) := by
      simpa only [hU0] using hU.continuousAt.tendsto
    filter_upwards [hUT.eventually hTaylor] with z hz
    have hArg : (τ : ℂ) * E z = (τ : ℂ) + U z := by rw [hEf]; simp [U, mul_add]
    have hNum : φ ((τ : ℂ) * E z) =
        (b : ℂ) * E z + z ^ 2 * (((τ : ℂ) * e z) ^ 2 * D (U z)) := by
      rw [hArg]
      change F (U z) = _
      rw [hz, hEf]
      have hc : (τ : ℂ) * deriv φ τ = (b : ℂ) := hCritical.symm.trans hValue
      dsimp only [U]
      linear_combination (z * e z) * hc
    have hEne : E z ≠ 0 := Complex.exp_ne_zero _
    dsimp only [Q, T]
    rw [hNum]
    field_simp [hbC, hEne]
  obtain ⟨L, hL, hLe⟩ := analytic_log1p_second_remainder
  let V : ℂ → ℂ := fun z => z ^ 2 * T z
  have hV : AnalyticAt ℂ V 0 := (analyticAt_id.pow 2).mul hT
  have hV0 : V 0 = 0 := by simp [V]
  let R₀ : ℂ → ℂ := fun z => T z + z ^ 2 * T z ^ 2 * L (V z)
  have hLV : AnalyticAt ℂ (L ∘ V) 0 := by
    have h : AnalyticAt ℂ L (V 0) := by rwa [hV0]
    exact h.comp hV
  have hR₀ : AnalyticAt ℂ R₀ 0 :=
    hT.add (((analyticAt_id.pow 2).mul (hT.pow 2)).mul hLV)
  have hR₀0 : R₀ 0 = -(v : ℂ) / 2 := by simpa only [R₀, zero_pow (by decide : 2 ≠ 0),
    zero_mul, add_zero] using hT0
  have hVT : Tendsto V (𝓝 0) (𝓝 0) := by
    simpa only [hV0] using hV.continuousAt.tendsto
  have hExp : Q =ᶠ[𝓝 0] (fun z => Complex.exp (z ^ 2 * R₀ z)) := by
    have hQne : ∀ᶠ z in 𝓝 0, (1 : ℂ) + V z ≠ 0 :=
      ((continuousAt_const.add hV.continuousAt).eventually_ne (by simp [hV0]))
    filter_upwards [hFactor, hVT.eventually hLe, hQne] with z hz hl hn
    have hLog : Complex.log (1 + V z) = z ^ 2 * R₀ z := by
      dsimp only [V, R₀] at hl ⊢
      linear_combination hl
    rw [← hLog, Complex.exp_log hn]
    exact hz
  refine ⟨R₀, hR₀, hR₀0, ?_⟩
  have hReal : Tendsto (fun t : ℝ => (t : ℂ)) (𝓝 0) (𝓝 0) := by
    have hAt : ContinuousAt (fun t : ℝ => (t : ℂ)) 0 := Complex.continuous_ofReal.continuousAt
    have hZero : (fun t : ℝ => (t : ℂ)) 0 = 0 := Complex.ofReal_zero
    rw [← hZero]
    exact hAt.tendsto
  exact hReal.eventually hExp

/-- The centered phase has its exact quadratic coefficient at the positive
critical point. The analytic logarithm is taken locally at the value one. -/
theorem inverse_critical_phase {φ : ℂ → ℂ} {τ b v : ℝ}
    (hφ : AnalyticAt ℂ φ (τ : ℂ)) (hb : b ≠ 0)
    (hValue : φ (τ : ℂ) = (b : ℂ)) (hCritical : φ (τ : ℂ) = (τ : ℂ) * deriv φ τ)
    (hVariance : (τ : ℂ) ^ 2 * iteratedDeriv 2 φ τ / (b : ℂ) = (v : ℂ)) :
    ∃ R : ℝ → ℂ, ContinuousAt R 0 ∧ R 0 = -(v : ℂ) / 2 ∧
      ∀ᶠ t : ℝ in 𝓝 0,
        φ ((τ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
            ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) =
          Complex.exp ((t : ℂ) ^ 2 * R t) := by
  obtain ⟨R, hR, hR0, hExp⟩ :=
    inverse_critical_phase_analytic hφ hb hValue hCritical hVariance
  refine ⟨fun t : ℝ => R (t : ℂ), ?_, ?_, hExp⟩
  · have h : ContinuousAt R ((0 : ℝ) : ℂ) := by
      simpa only [Complex.ofReal_zero] using hR.continuousAt
    exact h.comp Complex.continuous_ofReal.continuousAt
  · simpa only [Complex.ofReal_zero] using hR0

end WP.Analysis
end


noncomputable section

open Filter Set
open scoped Topology

namespace WP.Analysis

theorem analytic_real_coeff_value {f : ℂ → ℂ} {r x : ℝ}
    (hf : AnalyticOnNhd ℂ f (Metric.ball 0 r)) (hx : |x| < r)
    (hc : ∀ k : ℕ, (WP.coeff f k).im = 0) : f (x : ℂ) = ((f x).re : ℂ) := by
  have hs := hasSum_coeff_on_ball f r
    (fun z hz => (hf z hz).differentiableAt.differentiableWithinAt)
    (x : ℂ) (by simpa only [Complex.norm_real, Real.norm_eq_abs] using hx)
  have hi := Complex.hasSum_im hs
  have he (n : ℕ) : (WP.coeff f n * (x : ℂ) ^ n).im = 0 := by
    rw [← Complex.ofReal_pow, Complex.mul_im]
    simp only [Complex.ofReal_im, Complex.ofReal_re, hc, mul_zero, zero_mul, add_zero]
  simp only [he] at hi
  exact Complex.ext rfl (hi.unique hasSum_zero)

/-- The strictly positive masses at zero and one force a strict norm gap
away from zero on the centered angular period. -/
theorem inverse_phase_norm_lt_one {φ : ℂ → ℂ} {r τ b : ℝ}
    (hφ : AnalyticOnNhd ℂ φ (Metric.ball 0 r)) (hτ : 0 < τ) (hτr : τ < r)
    (hb : 0 < b) (hval : φ (τ : ℂ) = (b : ℂ))
    (hc : ∀ k : ℕ, (WP.coeff φ k).im = 0 ∧ 0 ≤ (WP.coeff φ k).re)
    (h0 : 0 < (WP.coeff φ 0).re) (h1 : 0 < (WP.coeff φ 1).re)
    {t : ℝ} (ht : t ∈ Icc (-Real.pi) Real.pi) (ht0 : t ≠ 0) :
    ‖φ ((τ : ℂ) * Complex.exp ((t : ℂ) * Complex.I)) /
        ((b : ℂ) * Complex.exp ((t : ℂ) * Complex.I))‖ < 1 := by
  let z := Complex.exp ((t : ℂ) * Complex.I)
  have hz : ‖z‖ = 1 := Complex.norm_exp_ofReal_mul_I t
  have hzne : z ≠ 1 := by
    intro he
    have hcos : Real.cos t = 1 := by
      simpa only [z, Complex.exp_ofReal_mul_I_re, Complex.one_re] using congrArg Complex.re he
    have hlo : -(2 * Real.pi) < t := by linarith [ht.1, Real.pi_pos]
    have hhi : t < 2 * Real.pi := by linarith [ht.2, Real.pi_pos]
    exact ht0 ((Real.cos_eq_one_iff_of_lt_of_lt hlo hhi).mp hcos)
  let p : ℕ → ℝ := fun n => (WP.coeff φ n).re * τ ^ n / b
  have hp (n : ℕ) : 0 ≤ p n := by
    exact div_nonneg (mul_nonneg (hc n).2 (pow_nonneg hτ.le _)) hb.le
  have hCoeff (n : ℕ) : WP.coeff φ n = ((WP.coeff φ n).re : ℂ) :=
    Complex.ext rfl (by simpa only [Complex.ofReal_im] using (hc n).1)
  have hsum (w : ℂ) (hw : ‖w‖ = 1) :
      HasSum (fun n : ℕ => (p n : ℂ) * w ^ n) (φ ((τ : ℂ) * w) / (b : ℂ)) := by
    have hn : ‖(τ : ℂ) * w‖ < r := by
      simpa only [norm_mul, Complex.norm_of_nonneg hτ.le, hw, mul_one] using hτr
    have hRaw := hasSum_coeff_on_ball φ r
      (fun u hu => (hφ u hu).differentiableAt.differentiableWithinAt) _ hn
    convert hRaw.div_const (b : ℂ) using 1
    ext n
    rw [hCoeff, mul_pow]
    push_cast [p]
    ring
  have hsumOne : HasSum p 1 := by
    apply Complex.hasSum_ofReal.mp
    simpa only [one_pow, mul_one, hval, div_self (Complex.ofReal_ne_zero.mpr hb.ne'),
      Complex.ofReal_one] using hsum 1 norm_one
  have hp0 : 0 < p 0 := by
    simpa only [p, pow_zero, mul_one] using div_pos h0 hb
  have hp1 : 0 < p 1 := by
    simpa only [p, pow_one] using div_pos (mul_pos h1 hτ) hb
  let c := min (p 0) (p 1)
  have hcp : 0 < c := lt_min hp0 hp1
  have hq := probability_power_series_minorization p hp hsumOne z _
    hz (hsum z hz) c hcp.le (min_le_left _ _) (min_le_right _ _)
  have hNorm := norm_one_add_unit_lt_two z hz hzne
  have hLess : ‖φ ((τ : ℂ) * z) / (b : ℂ)‖ < 1 := by
    linarith [mul_lt_mul_of_pos_left hNorm hcp]
  change ‖φ ((τ : ℂ) * z) / ((b : ℂ) * z)‖ < 1
  rwa [← div_div, norm_div, hz, div_one]

/-- Combine the local quadratic phase with its strict gap on the rest of the
period to bound every scaled circle by one integrable Gaussian. -/
theorem saddle_global_gaussian_bound {q R : ℝ → ℂ} {v : ℝ}
    (hq : Continuous q) (hv : 0 < v) (hR : ContinuousAt R 0)
    (hR0 : R 0 = -(v : ℂ) / 2)
    (hExp : ∀ᶠ t : ℝ in 𝓝 0, q t = Complex.exp ((t : ℂ) ^ 2 * R t))
    (hGap : ∀ t ∈ Icc (-Real.pi) Real.pi, t ≠ 0 → ‖q t‖ < 1) :
    ∃ β : ℝ, 0 < β ∧ ∀ t ∈ Icc (-Real.pi) Real.pi, ‖q t‖ ≤ Real.exp (-β * t ^ 2) := by
  have hRre : (R 0).re = -v / 2 := by
    calc
      _ = ((↑(-v / 2 : ℝ) : ℂ)).re := by
        rw [hR0,Complex.ofReal_div,Complex.ofReal_neg,Complex.ofReal_ofNat]
      _ = _ := Complex.ofReal_re _
  have hRe : ∀ᶠ t in 𝓝 0, (R t).re < -v / 4 := by
    have hlim : Tendsto (fun t => (R t).re) (𝓝 0) (𝓝 ((R 0).re)) :=
      Complex.continuous_re.continuousAt.tendsto.comp hR.tendsto
    exact hlim.eventually (eventually_lt_nhds (by rw [hRre]; linarith))
  have hNear : ∀ᶠ t in 𝓝 (0 : ℝ), ‖q t‖ ≤ Real.exp (-(v / 4) * t ^ 2) := by
    filter_upwards [hExp, hRe] with t he hr
    rw [he, Complex.norm_exp, Real.exp_le_exp, ← Complex.ofReal_pow, Complex.mul_re]
    simp only [Complex.ofReal_re, Complex.ofReal_im, zero_mul, sub_zero]
    simpa only [mul_comm, neg_div] using mul_le_mul_of_nonneg_right hr.le (sq_nonneg t)
  obtain ⟨r, hr, hLoc⟩ := Metric.eventually_nhds_iff.mp hNear
  let δ := min (r / 2) (Real.pi / 2)
  have hδ : 0 < δ := lt_min (half_pos hr) (half_pos Real.pi_pos)
  have hδπ : δ ≤ Real.pi := (min_le_right _ _).trans (half_le_self Real.pi_pos.le)
  have hδr : δ < r := (min_le_left _ _).trans_lt (half_lt_self hr)
  let edge := Icc (-Real.pi) Real.pi ∩ {t : ℝ | δ ≤ |t|}
  have hCompact : IsCompact edge :=
    isCompact_Icc.inter_right (isClosed_le continuous_const continuous_abs)
  have hEdge : edge.Nonempty := by
    refine ⟨Real.pi, ⟨⟨by linarith [Real.pi_pos], le_rfl⟩, ?_⟩⟩
    change δ ≤ |Real.pi|
    simpa only [abs_of_pos Real.pi_pos] using hδπ
  obtain ⟨t₀, ht₀, hmax⟩ := hCompact.exists_isMaxOn hEdge hq.norm.continuousOn
  have ht₀ne : t₀ ≠ 0 := by
    intro h
    have hle : δ ≤ |t₀| := ht₀.2
    rw [h, abs_zero] at hle
    exact (not_le_of_gt hδ) hle
  let κ := max (1 / 2 : ℝ) ‖q t₀‖
  have hκpos : 0 < κ := (by norm_num : (0 : ℝ) < 1 / 2).trans_le (le_max_left _ _)
  have hκlt : κ < 1 := max_lt (by norm_num) (hGap _ ht₀.1 ht₀ne)
  let βfar := -Real.log κ / Real.pi ^ 2
  have hβfar : 0 < βfar := div_pos (neg_pos.mpr (Real.log_neg hκpos hκlt)) (by positivity)
  let β := min (v / 4) βfar
  have hβ : 0 < β := lt_min (by positivity) hβfar
  refine ⟨β, hβ, fun t ht => ?_⟩
  by_cases hsmall : |t| < δ
  · have htNear : dist t 0 < r := by
      simpa only [Real.dist_eq, sub_zero] using hsmall.trans hδr
    refine (hLoc htNear).trans (Real.exp_le_exp.2 ?_)
    have hLe : β ≤ v / 4 := min_le_left _ _
    linarith [mul_le_mul_of_nonneg_right hLe (sq_nonneg t)]
  · have hAbs : |t| ≤ Real.pi := abs_le.mpr ht
    have hSquare : t ^ 2 ≤ Real.pi ^ 2 := by
      simpa only [sq_abs] using pow_le_pow_left₀ (abs_nonneg t) hAbs 2
    have hκ : ‖q t‖ ≤ κ :=
      ((isMaxOn_iff.mp hmax) t ⟨ht, le_of_not_gt hsmall⟩).trans (le_max_right _ _)
    have heq : κ = Real.exp (-βfar * Real.pi ^ 2) := by
      rw [show -βfar * Real.pi ^ 2 = Real.log κ by
        dsimp only [βfar]
        field_simp [Real.pi_ne_zero], Real.exp_log hκpos]
    rw [heq] at hκ
    refine hκ.trans (Real.exp_le_exp.2 ?_)
    have hLe : β ≤ βfar := min_le_right _ _
    calc
      -βfar * Real.pi ^ 2 ≤ -βfar * t ^ 2 :=
        mul_le_mul_of_nonpos_left hSquare (neg_nonpos.mpr hβfar.le)
      _ ≤ -β * t ^ 2 := mul_le_mul_of_nonneg_right (neg_le_neg hLe) (sq_nonneg t)

end WP.Analysis
end
