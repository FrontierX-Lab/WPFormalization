import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCAngleLogRatioMeasure
import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualBCTwoLeafTraceDifferential

/-! The two shifted traces are injective in the whole original strict
angle cell. The exact trace Jacobian is therefore a measured change of
coordinates on that cell. -/

noncomputable section
set_option autoImplicit false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.Brownian.BC.FiniteForestGeometry

private theorem sin_add_sin_sub_positive (a b : ℝ) (ha : 0 < a) (hb : 0 < b)
    (hab : a + b < Real.pi) : 0 < Real.sin (a+b) + Real.sin a - Real.sin b := by
  have h₀ : 0 < Real.sin (a/2) := Real.sin_pos_of_pos_of_lt_pi (half_pos ha) (by linarith)
  have h₁ : 0 < Real.cos ((a+b)/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have h₂ : 0 < Real.cos (b/2) := Real.cos_pos_of_mem_Ioo ⟨by linarith,by linarith⟩
  have hdiff : Real.sin (a+b) - Real.sin b = 2 * Real.sin (a/2) * Real.cos (a/2+b) := by
    rw [Real.sin_sub_sin,show (a+b-b)/2 = a/2 by ring,
      show (a+b+b)/2 = a/2+b by ring]
  have hself : Real.sin a = 2 * Real.sin (a/2) * Real.cos (a/2) := by
    conv_lhs => rw [show a = 2 * (a/2) by ring]
    exact Real.sin_two_mul _
  have hcos : Real.cos (a/2+b) + Real.cos (a/2) =
      2 * Real.cos ((a+b)/2) * Real.cos (b/2) := by
    rw [Real.cos_add_cos,show (a/2+b+a/2)/2 = (a+b)/2 by ring,
      show (a/2+b-a/2)/2 = b/2 by ring]
  calc
    0 < 4 * Real.sin (a/2) * Real.cos ((a+b)/2) * Real.cos (b/2) := by positivity
    _ = 2 * Real.sin (a/2) * (Real.cos (a/2+b) + Real.cos (a/2)) := by rw [hcos]; ring
    _ = (Real.sin (a+b) - Real.sin b) + Real.sin a := by rw [hdiff,hself]; ring
    _ = _ := by ring

/-- The two physical side ratios of a strict angle pair use the branch
`y < 1 + x` of the two-trace coordinate system. -/
theorem actual_bc_two_leaf_log_ratios_branch (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
    Real.exp (bcAngleLogLambdaRatios p).2 < 1 + Real.exp (bcAngleLogLambdaRatios p).1 := by
  obtain ⟨ha,hb,hab⟩ := hp
  have hA := Real.sin_pos_of_pos_of_lt_pi ha (by linarith)
  have hB := Real.sin_pos_of_pos_of_lt_pi hb (by linarith)
  have hS := Real.sin_pos_of_pos_of_lt_pi (add_pos ha hb) hab
  have h := sin_add_sin_sub_positive p.1 p.2 ha hb hab
  dsimp only [bcAngleLogLambdaRatios]
  simp only [Real.exp_sub, Real.exp_log hA, Real.exp_log hB, Real.exp_log hS]
  have h' := div_pos h hS
  rw [sub_div,add_div,div_self hS.ne'] at h'
  linarith

private theorem bc_trace_pair_recovers_first_ratio (p : ℝ × ℝ) :
    (bcTwoLeafTracePair p).2 / (bcTwoLeafTracePair p).1 = Real.exp p.1 := by
  have hX := Real.exp_pos p.1
  have hY := Real.exp_pos p.2
  have hS : 0 < Real.exp p.1 + Real.exp p.2 + 1 := by positivity
  dsimp only [bcTwoLeafTracePair]
  field_simp [hX.ne',hY.ne',hS.ne']

/-- The shifted traces determine their logarithmic coordinates on the
whole branch containing the strict cubic configurations. -/
theorem bc_two_leaf_trace_pair_injOn :
    InjOn bcTwoLeafTracePair {p | Real.exp p.2 < 1 + Real.exp p.1} := by
  intro p hp q hq h
  change Real.exp p.2 < 1 + Real.exp p.1 at hp
  change Real.exp q.2 < 1 + Real.exp q.1 at hq
  have hx := (bc_trace_pair_recovers_first_ratio p).symm.trans
    ((congrArg (fun z : ℝ × ℝ => z.2/z.1) h).trans (bc_trace_pair_recovers_first_ratio q))
  have hY := congrArg Prod.snd h
  let x := Real.exp p.1
  let y := Real.exp p.2
  let z := Real.exp q.2
  have hy : 0 < y := Real.exp_pos _
  have hz : 0 < z := Real.exp_pos _
  change (x+y+1)^2/y = (Real.exp q.1+z+1)^2/z at hY
  rw [← hx] at hY
  change (x+y+1)^2/y = (x+z+1)^2/z at hY
  have hq' : z < 1+x := by
    change Real.exp q.2 < 1 + Real.exp p.1
    rwa [hx]
  have hs : y*z < (1+x)^2 := by
    calc
      y*z < (1+x)*z := mul_lt_mul_of_pos_right hp hz
      _ < (1+x)*(1+x) := mul_lt_mul_of_pos_left hq' (by dsimp only [x]; positivity)
      _ = _ := by ring
  field_simp [hy.ne',hz.ne'] at hY
  have hprod : (z-y)*((1+x)^2-y*z) = 0 := by linear_combination hY
  have hyz : y = z := by
    rcases mul_eq_zero.mp hprod with h₀ | h₁
    · exact (sub_eq_zero.mp h₀).symm
    · exact ((sub_pos.mpr hs).ne' h₁).elim
  exact Prod.ext (Real.exp_injective hx) (Real.exp_injective hyz)

/-- The product of the two trace slopes is positive on the original
strict angle cell, so no absolute-value ambiguity enters its density. -/
theorem actual_bc_two_leaf_shifted_trace_det_pos (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
    0 < LinearMap.det (bcTwoLeafTracePairDerivative
      (bcAngleLogLambdaRatios p)).toLinearMap := by
  rw [bc_two_leaf_trace_pair_derivative_det]
  have h := sub_pos.mpr (actual_bc_two_leaf_log_ratios_branch p hp)
  dsimp only [bcTwoLeafTracePair]
  positivity

/-- The two shifted traces give a measured change of variables on the
original strict angle cell with the exact two-trace Jacobian. -/
theorem actual_bc_two_leaf_shifted_trace_pushforward :
    (((volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell).withDensity
      (fun p => ENNReal.ofReal
        (LinearMap.det (bcTwoLeafTracePairDerivative
          (bcAngleLogLambdaRatios p)).toLinearMap))).map
          (bcTwoLeafTracePair ∘ bcAngleLogLambdaRatios) =
      volume.restrict
        ((bcTwoLeafTracePair ∘ bcAngleLogLambdaRatios) '' actualBCTwoLeafOpenCell) := by
  let L (p : ℝ × ℝ) := (bcTwoLeafTracePairDerivative (bcAngleLogLambdaRatios p)).comp
    (bcAngleLogLambdaDerivative p)
  have hS : MeasurableSet actualBCTwoLeafOpenCell :=
    (measurableSet_lt measurable_const measurable_fst).inter
      ((measurableSet_lt measurable_const measurable_snd).inter
        (measurableSet_lt (measurable_fst.add measurable_snd) measurable_const))
  have hD (p : ℝ × ℝ) (hp : p ∈ actualBCTwoLeafOpenCell) :
      HasFDerivWithinAt (bcTwoLeafTracePair ∘ bcAngleLogLambdaRatios) (L p)
        actualBCTwoLeafOpenCell p :=
    ((bc_two_leaf_trace_pair_hasFDerivAt _).comp p
      (hasFDerivAt_bc_angle_log_lambda_ratios p.1 p.2 hp.1 hp.2.1 hp.2.2)).hasFDerivWithinAt
  have hI : InjOn (bcTwoLeafTracePair ∘ bcAngleLogLambdaRatios)
      actualBCTwoLeafOpenCell := by
    intro p hp q hq he
    apply actual_bc_angle_log_ratios_injOn hp hq
    apply bc_two_leaf_trace_pair_injOn (actual_bc_two_leaf_log_ratios_branch p hp)
      (actual_bc_two_leaf_log_ratios_branch q hq)
    exact he
  have h := map_withDensity_abs_det_fderiv_eq_addHaar (volume : Measure (ℝ × ℝ))
    hS.nullMeasurableSet hD hI
  have hρ : (fun p => ENNReal.ofReal |LinearMap.det (L p).toLinearMap|) =ᵐ[
      (volume : Measure (ℝ × ℝ)).restrict actualBCTwoLeafOpenCell]
      (fun p => ENNReal.ofReal
        (LinearMap.det (bcTwoLeafTracePairDerivative (bcAngleLogLambdaRatios p)).toLinearMap)) := by
    filter_upwards [ae_restrict_mem hS] with p hp
    change ENNReal.ofReal |LinearMap.det
      ((bcTwoLeafTracePairDerivative (bcAngleLogLambdaRatios p)).toLinearMap.comp
        (bcAngleLogLambdaDerivative p).toLinearMap)| = _
    rw [LinearMap.det_comp,actual_bc_angle_log_ratio_det p hp,mul_one,
      abs_of_pos (actual_bc_two_leaf_shifted_trace_det_pos p hp)]
  rwa [withDensity_congr_ae hρ] at h

end WP.V5.Brownian.BC.FiniteForestGeometry
