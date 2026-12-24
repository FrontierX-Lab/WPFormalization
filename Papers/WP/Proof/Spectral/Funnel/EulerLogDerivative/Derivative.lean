import Papers.WP.Proof.Spectral.Funnel.EulerLogDerivative.Product

/-! Differentiating the genuine primitive Euler product. All derivative
majorants are derived from the already proved actual orbital absolute mass. -/
noncomputable section
set_option autoImplicit false
set_option maxHeartbeats 0
set_option backward.isDefEq.respectTransparency.types false
open scoped Topology
namespace WP.V5.Spectral.EulerDerivative
open WP.V5.Task2.CriticalMoving.Next WP.Geometry.HyperbolicModel.PrimitiveAxisBridge
open WP.V5.Spectral ModelZeta FunnelCompact PrimitiveBlocks Set Filter Complex

lemma first_repetition_mass_summable (s : Waist) (a : ℝ) (ha : 1 < a) :
    Summable (fun p : Classes.Primitive (actualFunnelGroup s) => actualDirichletTerm a s (p, 0)) := by
  obtain ⟨C, _hC, hb⟩ := actual_dirichlet_compact_log_bound s.val a s.property ha
  exact (hb s le_rfl).1.prod_symm.prod_factor 0

lemma length_exponential_le_first (s : Waist) (a : ℝ)
    (p : Classes.Primitive (actualFunnelGroup s)) :
    Classes.length (actualFunnelGroup s) p * Real.exp (-a * Classes.length (actualFunnelGroup s) p) ≤
      actualDirichletTerm a s (p, 0) := by
  let x := Classes.length (actualFunnelGroup s) p
  have hx : 0 < x := Classes.length_pos _ p
  have hd : 0 < 1 - Real.exp (-x) := sub_pos.mpr (Real.exp_lt_one_iff.mpr (by linarith))
  have hde : 1 - Real.exp (-x) ≤ 1 := by linarith [Real.exp_pos (-x)]
  change x * Real.exp (-a * x) ≤ 2 * x * Real.exp (-a * (((0 + 1 : ℕ) : ℝ) * x)) /
    (1 - Real.exp (-(((0 + 1 : ℕ) : ℝ) * x)))
  norm_num only [Nat.cast_add, Nat.cast_zero, Nat.cast_one, zero_add, one_mul]
  apply (le_div_iff₀ hd).2
  have hA : 0 ≤ x * Real.exp (-a * x) := by positivity
  nlinarith [mul_nonneg hA (sub_nonneg.mpr hde)]

lemma base_logDeriv_norm_bound (s : Waist) (p : EulerIndex s) (z : ℂ) (hz : 1 < z.re) :
    ‖logDeriv (baseFactor s p) z‖ ≤
      (actualDirichletTerm z.re s (p.1, 0) / (1 - Real.exp (-z.re * s.val))) *
        Real.exp (-s.val) ^ p.2 := by
  let x := Classes.length (actualFunnelGroup s) p.1
  have hx : 0 < x := Classes.length_pos _ p.1
  have hxs : s.val ≤ x := actual_primitive_length_ge_waist s p.1
  have hd : 0 < 1 - Real.exp (-z.re * s.val) := by
    apply sub_pos.mpr
    apply Real.exp_lt_one_iff.mpr
    nlinarith [s.property]
  have hden : 1 - Real.exp (-z.re * s.val) ≤ ‖waistBaseFactor x p.2 z‖ := by
    apply le_trans _ (waist_factor_denominator_lower x hx p.2 z)
    apply sub_le_sub_left
    exact Real.exp_le_exp.mpr (by nlinarith)
  change ‖logDeriv (waistBaseFactor x p.2) z‖ ≤ _
  rw [waist_base_factor_logDeriv, norm_div, norm_mul, Complex.norm_real,
    Real.norm_eq_abs, abs_of_pos hx]
  calc
    _ ≤ (x * (Real.exp (-z.re * x) * Real.exp (-s.val) ^ p.2)) /
        ‖waistBaseFactor x p.2 z‖ := by
      exact div_le_div_of_nonneg_right
        (mul_le_mul_of_nonneg_left (pair_exponential_bound s z.re p z le_rfl) hx.le)
        (norm_nonneg _)
    _ ≤ (x * (Real.exp (-z.re * x) * Real.exp (-s.val) ^ p.2)) /
        (1 - Real.exp (-z.re * s.val)) :=
      div_le_div_of_nonneg_left (by positivity) hd hden
    _ ≤ (actualDirichletTerm z.re s (p.1, 0) * Real.exp (-s.val) ^ p.2) /
        (1 - Real.exp (-z.re * s.val)) := by
      apply div_le_div_of_nonneg_right _ hd.le
      rw [← mul_assoc]
      exact mul_le_mul_of_nonneg_right (length_exponential_le_first s z.re p.1) (by positivity)
    _ = _ := by ring

lemma base_logDeriv_summable (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    Summable (fun p : EulerIndex s => logDeriv (baseFactor s p) z) := by
  have hg := summable_geometric_of_lt_one (Real.exp_pos (-s.val)).le
    (Real.exp_lt_one_iff.mpr (by linarith [s.property]))
  have hm : Summable (fun p : EulerIndex s =>
      (actualDirichletTerm z.re s (p.1, 0) / (1 - Real.exp (-z.re * s.val))) *
        Real.exp (-s.val) ^ p.2) := by
    apply (summable_prod_of_nonneg (fun p => by
      have hn := positive_repetition_term_nonneg (z := z.re) (Classes.length_pos _ p.1) 0
      have hd : 0 ≤ 1 - Real.exp (-z.re * s.val) := by
        apply sub_nonneg.mpr
        apply Real.exp_le_one_iff.mpr
        nlinarith [s.property]
      exact mul_nonneg (div_nonneg hn hd) (by positivity))).2
    refine ⟨fun p => hg.mul_left (actualDirichletTerm z.re s (p, 0) / (1 - Real.exp (-z.re * s.val))), ?_⟩
    simp_rw [tsum_mul_left]
    exact ((first_repetition_mass_summable s z.re hz).div_const _).mul_right _
  exact hm.of_norm_bounded (fun p => base_logDeriv_norm_bound s p z hz)

lemma base_logDeriv_eq_sum (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (baseProduct s) z = ∑' p : EulerIndex s,
      logDeriv (baseFactor s p) z := by
  let a := (1 + z.re) / 2
  have ha : 1 < a := by dsimp [a]; linarith
  have haz : z ∈ rightHalfPlane a := by change (1 + z.re) / 2 < z.re; linarith
  exact logDeriv_tprod_eq_tsum (rightHalfPlane_isOpen a) haz
    (fun p => base_factor_ne_zero s p z (by linarith))
    (fun p => by unfold baseFactor waistBaseFactor; fun_prop)
    (base_logDeriv_summable s z hz) (base_locally_uniform s a ha) (base_ne_zero s z hz)

lemma actual_euler_logDeriv_eq_pair_sum (s : Waist) (z : ℂ) (hz : 1 < z.re) :
    logDeriv (actualEulerProduct s) z = 2 * ∑' p : EulerIndex s,
      logDeriv (baseFactor s p) z := by
  have he : actualEulerProduct s =ᶠ[𝓝 z] (fun w => baseProduct s w ^ 2) := by
    filter_upwards [(rightHalfPlane_isOpen 1).mem_nhds hz] with w hw
    exact actual_euler_eq_base_square s w hw
  have hd := (base_differentiableOn s ((1 + z.re) / 2) (by linarith)) z
    (by change (1 + z.re) / 2 < z.re; linarith)
  rw [(logDeriv_congr_nhds he).self_of_nhds,
    logDeriv_fun_pow (hd.differentiableAt ((rightHalfPlane_isOpen ((1 + z.re) / 2)).mem_nhds
      (by change (1 + z.re) / 2 < z.re; linarith))), base_logDeriv_eq_sum s z hz]
  norm_num

end WP.V5.Spectral.EulerDerivative
