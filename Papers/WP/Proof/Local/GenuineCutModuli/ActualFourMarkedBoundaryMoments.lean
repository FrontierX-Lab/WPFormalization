import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Complex.Trigonometric
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Linarith
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.Analysis.SpecialFunctions.Log.Deriv
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.NumberTheory.ZetaValues
import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Tactic.LinearCombination
import Mathlib.Analysis.Calculus.ParametricIntegral

/-! Algebraic and logarithmic forms of the boundary gap used by the
four-marked Fenchel–Nielsen unfolding. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.GenuineChildCut

/-- The logarithm of the exponential boundary term with parameter `a`
and internal geodesic length `z`. -/
def fourMarkedGapLogarithm (a z : ℝ) : ℝ :=
  Real.log (1 + Real.exp ((a - z) / 2))

/-- The boundary gap for the distinguished geodesic boundary of length
`x`, the other boundary of length `y`, and the internal cuff of length `z`. -/
def fourMarkedBoundaryGap (x y z : ℝ) : ℝ :=
  x - Real.log ((Real.cosh (y / 2) + Real.cosh ((z + x) / 2)) /
    (Real.cosh (y / 2) + Real.cosh ((z - x) / 2)))

private theorem cosh_sum_factor (y t : ℝ) :
    Real.cosh (y / 2) + Real.cosh (t / 2) =
      Real.exp (t / 2) / 2 * (1 + Real.exp ((y - t) / 2)) *
        (1 + Real.exp ((-y - t) / 2)) := by
  rw [Real.cosh_eq, Real.cosh_eq]
  have h₁ : Real.exp (t / 2) * Real.exp ((y - t) / 2) = Real.exp (y / 2) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₂ : Real.exp (t / 2) * Real.exp ((-y - t) / 2) = Real.exp (-(y / 2)) := by
    rw [← Real.exp_add]
    congr 1
    ring
  have h₃ : Real.exp (t / 2) * (Real.exp ((y - t) / 2) * Real.exp ((-y - t) / 2)) =
      Real.exp (-(t / 2)) := by
    rw [← Real.exp_add, ← Real.exp_add]
    congr 1
    ring
  calc
    _ = (Real.exp (t / 2) + Real.exp (t / 2) * Real.exp ((y - t) / 2) +
        Real.exp (t / 2) * Real.exp ((-y - t) / 2) +
        Real.exp (t / 2) * (Real.exp ((y - t) / 2) * Real.exp ((-y - t) / 2))) / 2 := by
      rw [h₁, h₂, h₃]
      ring
    _ = _ := by ring

private theorem log_cosh_sum (y t : ℝ) :
    Real.log (Real.cosh (y / 2) + Real.cosh (t / 2)) =
      t / 2 - Real.log 2 + fourMarkedGapLogarithm y t + fourMarkedGapLogarithm (-y) t := by
  unfold fourMarkedGapLogarithm
  rw [cosh_sum_factor, Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity), Real.log_div (by positivity) (by positivity),
    Real.log_exp]

/-- In the length normalization of the original boundary polynomial, the
actual gap splits into four exponentially decaying logarithms. -/
theorem fourMarkedBoundaryGap_eq_gapLogarithms (x y z : ℝ) :
    fourMarkedBoundaryGap x y z =
      fourMarkedGapLogarithm (x + y) z + fourMarkedGapLogarithm (x - y) z -
        fourMarkedGapLogarithm (-x + y) z - fourMarkedGapLogarithm (-x - y) z := by
  have hn : 0 < Real.cosh (y / 2) + Real.cosh ((z + x) / 2) :=
    add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  have hd : 0 < Real.cosh (y / 2) + Real.cosh ((z - x) / 2) :=
    add_pos (Real.cosh_pos _) (Real.cosh_pos _)
  unfold fourMarkedBoundaryGap
  rw [Real.log_div hn.ne' hd.ne', log_cosh_sum, log_cosh_sum]
  have hp (a : ℝ) : fourMarkedGapLogarithm a (z + x) = fourMarkedGapLogarithm (a - x) z := by
    have h : (a - (z + x)) / 2 = (a - x - z) / 2 := by ring
    simp only [fourMarkedGapLogarithm, h]
  have hm (a : ℝ) : fourMarkedGapLogarithm a (z - x) = fourMarkedGapLogarithm (a + x) z := by
    have h : (a - (z - x)) / 2 = (a + x - z) / 2 := by ring
    simp only [fourMarkedGapLogarithm, h]
  rw [hp y, hp (-y), hm y, hm (-y)]
  have h₁ : y + x = x + y := add_comm _ _
  have h₂ : -y + x = x - y := by ring
  have h₃ : y - x = -x + y := by ring
  have h₄ : -y - x = -x - y := by ring
  rw [h₁, h₂, h₃, h₄]
  ring

/-- Reflection of the scalar logarithm converts its odd part into an
exact linear term, before integrating the four boundary gap terms. -/
theorem fourMarkedGapLogarithm_reflection (z : ℝ) :
    fourMarkedGapLogarithm 0 (-z) = z / 2 + fourMarkedGapLogarithm 0 z := by
  unfold fourMarkedGapLogarithm
  simp only [zero_sub, neg_neg]
  have h : 1 + Real.exp (z / 2) = Real.exp (z / 2) * (1 + Real.exp (-z / 2)) := by
    rw [mul_add, mul_one, ← Real.exp_add, show z / 2 + -z / 2 = 0 by ring, Real.exp_zero]
    exact add_comm _ _
  rw [h, Real.log_mul (by positivity) (by positivity), Real.log_exp]

/-- For nonnegative distinguished length each of the two reflected
logarithmic differences contributes a nonnegative amount. -/
theorem fourMarkedBoundaryGap_nonneg (x y z : ℝ) (hx : 0 ≤ x) :
    0 ≤ fourMarkedBoundaryGap x y z := by
  have hm (a b : ℝ) (hab : a ≤ b) :
      fourMarkedGapLogarithm a z ≤ fourMarkedGapLogarithm b z := by
    unfold fourMarkedGapLogarithm
    apply Real.log_le_log (by positivity)
    apply add_le_add le_rfl
    exact Real.exp_le_exp.mpr (by linarith)
  rw [fourMarkedBoundaryGap_eq_gapLogarithms]
  linarith [hm (-x + y) (x + y) (by linarith), hm (-x - y) (x - y) (by linarith)]

end WP.V5.GenuineChildCut

end

/-! The scalar logarithm in the first moment of a four-marked boundary gap. -/
noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.GenuineChildCut

private def gapSeriesTerm (c : ℝ) (n : ℕ) (z : ℝ) : ℝ :=
  Real.exp ((-c * (n + 1 : ℝ)) * z) / (n + 1 : ℝ)

private theorem gapSeriesTerm_integral (c : ℝ) (hc : 0 < c) (n : ℕ) :
    (∫ z in Ioi (0 : ℝ), gapSeriesTerm c n z) =
      (1 / c) * (1 / (n + 1 : ℝ) ^ 2) := by
  have hn : 0 < (n + 1 : ℝ) := by positivity
  have hcn : -c * (n + 1 : ℝ) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hn
  unfold gapSeriesTerm
  rw [integral_div, integral_exp_mul_Ioi hcn, mul_zero, Real.exp_zero]
  field_simp

private theorem gapSeriesTerm_hasSum (c : ℝ) (hc : 0 < c) (z : ℝ) (hz : 0 < z) :
    HasSum (fun n : ℕ => gapSeriesTerm c n z) (-Real.log (1 - Real.exp (-c * z))) := by
  have h : |Real.exp (-c * z)| < 1 := by
    rw [abs_of_pos (Real.exp_pos _), Real.exp_lt_one_iff]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos hc) hz
  have e : (fun n : ℕ => gapSeriesTerm c n z) =
      fun n : ℕ => Real.exp (-c * z) ^ (n + 1) / (n + 1 : ℝ) := by
    funext n
    unfold gapSeriesTerm
    rw [← Real.exp_nat_mul, Nat.cast_add_one]
    ring_nf
  rw [e]
  exact Real.hasSum_pow_div_log_of_abs_lt_one h

private theorem gapNegativeLog_integral (c : ℝ) (hc : 0 < c) :
    (∫ z in Ioi (0 : ℝ), -Real.log (1 - Real.exp (-c * z))) =
      1 / c * (Real.pi ^ 2 / 6) := by
  have hz : HasSum (fun n : ℕ => (1 : ℝ) / (n + 1 : ℝ) ^ 2) (Real.pi ^ 2 / 6) := by
    simpa using (hasSum_nat_add_iff' 1).mpr hasSum_zeta_two
  have hInt (n : ℕ) : IntegrableOn (gapSeriesTerm c n) (Ioi (0 : ℝ)) := by
    have hn : -c * (n + 1 : ℝ) < 0 := mul_neg_of_neg_of_pos (neg_neg_of_pos hc) (by positivity)
    exact (integrableOn_exp_mul_Ioi hn 0).div_const _
  have hSum : Summable fun n : ℕ => ∫ z in Ioi (0 : ℝ), ‖gapSeriesTerm c n z‖ := by
    have hTerm (n : ℕ) (z : ℝ) : ‖gapSeriesTerm c n z‖ = gapSeriesTerm c n z :=
      Real.norm_of_nonneg (by unfold gapSeriesTerm; positivity)
    simp_rw [hTerm, gapSeriesTerm_integral c hc]
    exact (hz.mul_left (1 / c)).summable
  calc
    _ = ∫ z in Ioi (0 : ℝ), ∑' n, gapSeriesTerm c n z := by
      apply setIntegral_congr_fun measurableSet_Ioi
      intro z hz'
      exact (gapSeriesTerm_hasSum c hc z hz').tsum_eq.symm
    _ = ∑' n, ∫ z in Ioi (0 : ℝ), gapSeriesTerm c n z :=
      (integral_tsum_of_summable_integral_norm hInt hSum).symm
    _ = _ := by
      simp_rw [gapSeriesTerm_integral c hc]
      exact (hz.mul_left (1 / c)).tsum_eq

private theorem gapNegativeLog_integrable (c : ℝ) (hc : 0 < c) :
    IntegrableOn (fun z : ℝ => -Real.log (1 - Real.exp (-c * z))) (Ioi (0 : ℝ)) := by
  by_contra h
  have hz := (gapNegativeLog_integral c hc).symm.trans (integral_undef h)
  exact (show 0 < 1 / c * (Real.pi ^ 2 / 6) by positivity).ne' hz

/-- The real logarithm appearing in the reflected boundary-coordinate
integral has exactly the normalization required by the four-marked slice. -/
theorem fourMarkedGapLogarithm_integral_zero :
    (∫ z in Ioi (0 : ℝ), Real.log (1 + Real.exp (-z / 2))) = Real.pi ^ 2 / 6 := by
  let f (c z : ℝ) := -Real.log (1 - Real.exp (-c * z))
  have h (z : ℝ) (hz : 0 < z) : Real.log (1 + Real.exp (-z / 2)) =
      f (1 / 2) z - f 1 z := by
    let q := Real.exp (-z / 2)
    have hq : q < 1 := Real.exp_lt_one_iff.mpr (by linarith)
    have hq' : 0 < q := Real.exp_pos _
    have hs : Real.exp (-1 * z) = q ^ 2 := by
      unfold q
      rw [← Real.exp_nat_mul]
      congr 1
      push_cast
      ring
    change Real.log (1 + q) = -Real.log (1 - Real.exp (-(1 / 2) * z)) -
      -Real.log (1 - Real.exp (-1 * z))
    rw [show -(1 / 2 : ℝ) * z = -z / 2 by ring, hs]
    change Real.log (1 + q) = -Real.log (1 - q) - -Real.log (1 - q ^ 2)
    rw [show 1 - q ^ 2 = (1 - q) * (1 + q) by ring,
      Real.log_mul (sub_pos.mpr hq).ne' (by positivity)]
    ring
  calc
    _ = ∫ z in Ioi (0 : ℝ), f (1 / 2) z - f 1 z := by
      apply setIntegral_congr_fun measurableSet_Ioi
      exact h
    _ = _ := by
      rw [integral_sub (gapNegativeLog_integrable (1 / 2) (by norm_num))
        (gapNegativeLog_integrable 1 (by norm_num))]
      rw [gapNegativeLog_integral (1 / 2) (by norm_num), gapNegativeLog_integral 1 (by norm_num)]
      ring

end WP.V5.GenuineChildCut

end

/-! The actual internal cuff length is the twist period. Its weight produces
an explicit cubic first moment of the scalar boundary-gap kernel. -/
noncomputable section
set_option autoImplicit false

open Set MeasureTheory

namespace WP.V5.GenuineChildCut

private abbrev L := fourMarkedGapLogarithm 0

private theorem gapLog_continuous (a : ℝ) : Continuous (fourMarkedGapLogarithm a) := by
  have h : Continuous (fun t : ℝ => 1 + Real.exp ((a - t) / 2)) := by fun_prop
  exact h.log (fun _ => (add_pos one_pos (Real.exp_pos _)).ne')

private theorem gapLog_nonnegative (a t : ℝ) : 0 ≤ fourMarkedGapLogarithm a t := by
  unfold fourMarkedGapLogarithm
  apply Real.log_nonneg
  exact le_add_of_nonneg_right (Real.exp_pos _).le

private theorem gapLog_bound (a t : ℝ) :
    fourMarkedGapLogarithm a t ≤ Real.exp (a / 2) * Real.exp (-(1 / 2) * t) := by
  rw [← Real.exp_add, show a / 2 + -(1 / 2) * t = (a - t) / 2 by ring]
  unfold fourMarkedGapLogarithm
  exact (Real.log_le_sub_one_of_pos (by positivity)).trans (by linarith)

private theorem gapLog_integrable : IntegrableOn L (Ioi (0 : ℝ)) := by
  by_contra h
  have he : (∫ t in Ioi (0 : ℝ), L t) = Real.pi ^ 2 / 6 := by
    simpa only [L, fourMarkedGapLogarithm, zero_sub] using fourMarkedGapLogarithm_integral_zero
  exact (show 0 < Real.pi ^ 2 / 6 by positivity).ne' (he.symm.trans (integral_undef h))

private theorem weighted_gapLog_integrable (a : ℝ) :
    IntegrableOn (fun t => t * fourMarkedGapLogarithm a t) (Ioi (0 : ℝ)) := by
  have h : IntegrableOn (fun t : ℝ => t * Real.exp (-(1 / 2) * t)) (Ioi 0) := by
    simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
      (s := 1) (p := 1) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
  refine Integrable.mono' (h.const_mul (Real.exp (a / 2)))
    (continuous_id.mul (gapLog_continuous a)).aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_Ioi] with t ht
  have ht' : 0 ≤ t := (mem_Ioi.mp ht).le
  rw [Real.norm_of_nonneg (mul_nonneg ht' (gapLog_nonnegative a t))]
  exact (mul_le_mul_of_nonneg_left (gapLog_bound a t) ht').trans (le_of_eq (by ring))

private def firstMoment (a : ℝ) := ∫ t in Ioi (0 : ℝ), t * fourMarkedGapLogarithm a t

private def shifted (a t : ℝ) := (t + a) * L t

private theorem shifted_continuous (a : ℝ) : Continuous (shifted a) :=
  (continuous_id.add continuous_const).mul (gapLog_continuous 0)

private theorem firstMoment_change (a : ℝ) :
    firstMoment a = ∫ t in Ioi (-a), shifted a t := by
  let f := fun t : ℝ => t + -a
  have hf : MeasurableEmbedding f :=
    (Homeomorph.addRight (-a)).isClosedEmbedding.measurableEmbedding
  have hs : f ⁻¹' Ioi (-a) = Ioi 0 := by
    ext t
    simp only [mem_preimage, mem_Ioi, f]
    constructor <;> intro h <;> linarith
  calc
    _ = ∫ t in f ⁻¹' Ioi (-a), shifted a (f t) := by
      rw [hs]
      apply setIntegral_congr_fun measurableSet_Ioi
      intro t _
      have h : (0 - f t) / 2 = (a - t) / 2 := by unfold f; ring
      simp only [shifted, L, fourMarkedGapLogarithm, h]
      unfold f
      ring
    _ = ∫ t in Ioi (-a), shifted a t ∂Measure.map f volume :=
      (hf.setIntegral_map _ _).symm
    _ = _ := by rw [show Measure.map f volume = volume from map_add_right_eq_self _ _]

private theorem firstMoment_split (a : ℝ) :
    firstMoment a = (∫ t in -a..0, shifted a t) +
      (firstMoment 0 + a * (Real.pi ^ 2 / 6)) := by
  have hi : IntegrableOn (shifted a) (Ioi 0) := by
    have h₀ := weighted_gapLog_integrable 0
    have h₁ := gapLog_integrable.const_mul a
    have he : shifted a = (fun t : ℝ => t * fourMarkedGapLogarithm 0 t) +
        (fun t : ℝ => a * L t) := by
      funext t
      exact add_mul t a (L t)
    rw [he]
    exact h₀.add h₁
  have hL : (∫ t in Ioi (0 : ℝ), L t) = Real.pi ^ 2 / 6 := by
    simpa only [L, fourMarkedGapLogarithm, zero_sub] using fourMarkedGapLogarithm_integral_zero
  rw [firstMoment_change, ← intervalIntegral.integral_interval_add_Ioi'
    ((shifted_continuous a).intervalIntegrable (-a) 0) hi]
  congr 1
  simp only [shifted, add_mul]
  rw [integral_add (weighted_gapLog_integrable 0) (gapLog_integrable.const_mul a),
    integral_const_mul, hL, firstMoment]

private theorem shifted_reflection (a : ℝ) :
    (∫ t in -a..0, shifted a t) - (∫ t in -(-a)..0, shifted (-a) t) = a ^ 3 / 12 := by
  have hp : (∫ t in -a..0, shifted a t) = ∫ t in (0 : ℝ)..a, shifted a (-t) := by
    rw [intervalIntegral.integral_comp_neg, neg_zero]
  have hi : IntervalIntegrable (fun t : ℝ => shifted a (-t)) volume 0 a :=
    ((shifted_continuous a).comp continuous_neg).intervalIntegrable _ _
  rw [hp, neg_neg, intervalIntegral.integral_symm 0 a, sub_neg_eq_add,
    ← intervalIntegral.integral_add hi ((shifted_continuous (-a)).intervalIntegrable _ _)]
  calc
    _ = ∫ t in (0 : ℝ)..a, a / 2 * t - (1 / 2) * t ^ 2 := by
      apply intervalIntegral.integral_congr
      intro t _
      simp only [shifted, L, fourMarkedGapLogarithm_reflection]
      ring
    _ = _ := by
      have h₁ : Continuous (fun t : ℝ => a / 2 * t) := continuous_const.mul continuous_id
      have h₂ : Continuous (fun t : ℝ => (1 / 2) * t ^ 2) :=
        continuous_const.mul (continuous_id.pow 2)
      rw [intervalIntegral.integral_sub (h₁.intervalIntegrable _ _) (h₂.intervalIntegrable _ _),
        intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
        integral_id, integral_pow]
      norm_num
      ring

private theorem firstMoment_antisymmetric (a : ℝ) :
    firstMoment a - firstMoment (-a) = a ^ 3 / 12 + a * Real.pi ^ 2 / 3 := by
  rw [firstMoment_split a, firstMoment_split (-a)]
  linarith [shifted_reflection a]

/-- Integration of the scalar boundary gap with the actual twist-period
weight. This formula includes vanishing external lengths. -/
theorem fourMarkedBoundaryGap_firstMoment (x y : ℝ) :
    (∫ z in Ioi (0 : ℝ), z * fourMarkedBoundaryGap x y z) =
      x * (x ^ 2 / 6 + y ^ 2 / 2 + 2 * Real.pi ^ 2 / 3) := by
  simp_rw [fourMarkedBoundaryGap_eq_gapLogarithms, mul_sub, mul_add]
  have hu := weighted_gapLog_integrable (x + y)
  have hv := weighted_gapLog_integrable (x - y)
  have hw := weighted_gapLog_integrable (-x + y)
  have hd := weighted_gapLog_integrable (-x - y)
  have huv : IntegrableOn (fun t : ℝ => t * fourMarkedGapLogarithm (x + y) t +
      t * fourMarkedGapLogarithm (x - y) t) (Ioi 0) := hu.add hv
  have huvw : IntegrableOn (fun t : ℝ => t * fourMarkedGapLogarithm (x + y) t +
      t * fourMarkedGapLogarithm (x - y) t - t * fourMarkedGapLogarithm (-x + y) t)
      (Ioi 0) := huv.sub hw
  rw [integral_sub huvw hd, integral_sub huv hw, integral_add hu hv]
  change firstMoment (x + y) + firstMoment (x - y) - firstMoment (-x + y) -
    firstMoment (-x - y) = _
  rw [show -x + y = -(x - y) by ring, show -x - y = -(x + y) by ring]
  linear_combination firstMoment_antisymmetric (x + y) + firstMoment_antisymmetric (x - y)

/-- Summing over the three other labelled boundaries gives the same
length polynomial as the shifted pairing on the compactified family. -/
theorem fourMarkedBoundaryGap_sum_firstMoments (lengths : Fin 4 → ℝ) :
    (∑ i : Fin 3, ∫ z in Ioi (0 : ℝ),
      z * fourMarkedBoundaryGap (lengths 0) (lengths i.succ) z) =
      lengths 0 * (2 * Real.pi ^ 2 + ∑ j, lengths j ^ 2 / 2) := by
  simp_rw [fourMarkedBoundaryGap_firstMoment]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

/-- Division by a positive distinguished length gives the physical
squared-length normalization. -/
theorem fourMarkedBoundaryGap_sum_normalized (lengths : Fin 4 → ℝ) (h : 0 < lengths 0) :
    (∑ i : Fin 3, ∫ z in Ioi (0 : ℝ),
      z * fourMarkedBoundaryGap (lengths 0) (lengths i.succ) z) / lengths 0 =
      2 * Real.pi ^ 2 + ∑ j, lengths j ^ 2 / 2 := by
  rw [fourMarkedBoundaryGap_sum_firstMoments, mul_div_cancel_left₀ _ h.ne']

end WP.V5.GenuineChildCut

end

/-! The zero-length distinguished cuff is obtained from the derivative
of the ordinary boundary gap. Its first moment is the finite physical
cusp normalization, including other boundary lengths equal to zero. -/

noncomputable section
set_option autoImplicit false

open Set Filter MeasureTheory
open scoped Topology

namespace WP.V5.GenuineChildCut

/-- The boundary kernel is measurable in the internal length coordinate. -/
theorem fourMarkedBoundaryGap_measurable (x y : ℝ) : Measurable (fourMarkedBoundaryGap x y) := by
  have h := gapLog_continuous
  have hgap : fourMarkedBoundaryGap x y = fun t =>
      fourMarkedGapLogarithm (x + y) t + fourMarkedGapLogarithm (x - y) t -
        fourMarkedGapLogarithm (-x + y) t - fourMarkedGapLogarithm (-x - y) t :=
    funext (fourMarkedBoundaryGap_eq_gapLogarithms x y)
  rw [hgap]
  exact ((((h _).add (h _)).sub (h _)).sub (h _)).measurable

private def logistic (a z : ℝ) : ℝ :=
  Real.exp ((a - z) / 2) / (1 + Real.exp ((a - z) / 2))

private def gapSlope (x y z : ℝ) : ℝ :=
  (logistic (x + y) z + logistic (x - y) z +
    logistic (-x + y) z + logistic (-x - y) z) / 2

/-- Physical gap for a distinguished cusp, with the same remaining labelled
length and internal cuff length as the geodesic-boundary gap. -/
def fourMarkedCuspGap (y z : ℝ) : ℝ :=
  (1 + Real.exp ((z - y) / 2))⁻¹ + (1 + Real.exp ((z + y) / 2))⁻¹

private theorem logistic_eq (a z : ℝ) :
    logistic a z = (1 + Real.exp ((z - a) / 2))⁻¹ := by
  rw [show (z - a) / 2 = -((a - z) / 2) by ring, Real.exp_neg, logistic]
  have h := Real.exp_pos ((a - z) / 2)
  field_simp
  ring

private theorem gapSlope_zero (y z : ℝ) : gapSlope 0 y z = fourMarkedCuspGap y z := by
  simp only [gapSlope, logistic_eq, neg_zero, zero_add, zero_sub, sub_neg_eq_add,
    fourMarkedCuspGap]
  ring

private theorem gapLogarithm_hasDerivAt (a z : ℝ) :
    HasDerivAt (fun t => fourMarkedGapLogarithm t z) (logistic a z / 2) a := by
  have hd := (((hasDerivAt_id' a).sub_const z).div_const 2).exp
  have hr := (hd.const_add 1).log (by positivity)
  refine hr.congr_deriv ?_
  change Real.exp ((a - z) / 2) * (1 / 2) / (1 + Real.exp ((a - z) / 2)) = _
  unfold logistic
  ring

private theorem gap_hasDerivAt (x y z : ℝ) :
    HasDerivAt (fun t => fourMarkedBoundaryGap t y z) (gapSlope x y z) x := by
  have h₁ := (gapLogarithm_hasDerivAt (x + y) z).comp x ((hasDerivAt_id' x).add_const y)
  have h₂ := (gapLogarithm_hasDerivAt (x - y) z).comp x ((hasDerivAt_id' x).sub_const y)
  have h₃ := (gapLogarithm_hasDerivAt (-x + y) z).comp x ((hasDerivAt_id' x).neg.add_const y)
  have h₄ := (gapLogarithm_hasDerivAt (-x - y) z).comp x ((hasDerivAt_id' x).neg.sub_const y)
  simp_rw [fourMarkedBoundaryGap_eq_gapLogarithms]
  refine (((h₁.add h₂).sub h₃).sub h₄).congr_deriv ?_
  unfold gapSlope
  ring

/-- The cusp observable is exactly the infinitesimal response to opening
the original distinguished geodesic boundary. -/
theorem fourMarkedBoundaryGap_hasDerivAt_zero (y z : ℝ) :
    HasDerivAt (fun t => fourMarkedBoundaryGap t y z) (fourMarkedCuspGap y z) 0 := by
  rw [← gapSlope_zero]
  exact gap_hasDerivAt 0 y z

private theorem slope_bound {x : ℝ} (hx : x ∈ Ioo (-1 : ℝ) 1) (y z : ℝ) :
    |gapSlope x y z| ≤
      2 * Real.exp ((1 + |y|) / 2) * Real.exp (-(1 / 2) * z) := by
  let b := Real.exp ((1 + |y|) / 2) * Real.exp (-(1 / 2) * z)
  have h (a : ℝ) (ha : a ≤ 1 + |y|) : logistic a z ≤ b := by
    unfold logistic b
    rw [← Real.exp_add]
    apply (div_le_self (Real.exp_pos _).le
      (le_add_of_nonneg_right (Real.exp_pos _).le)).trans
    exact Real.exp_le_exp.mpr (by linarith)
  have h0 : 0 ≤ gapSlope x y z := by unfold gapSlope logistic; positivity
  rw [abs_of_nonneg h0]
  have b₁ := h (x + y) (by linarith [hx.2, le_abs_self y])
  have b₂ := h (x - y) (by linarith [hx.2, neg_le_abs y])
  have b₃ := h (-x + y) (by linarith [hx.1, le_abs_self y])
  have b₄ := h (-x - y) (by linarith [hx.1, neg_le_abs y])
  rw [mul_assoc]
  change gapSlope x y z ≤ 2 * b
  unfold gapSlope
  linarith

private theorem cuspKernel_continuous (y : ℝ) : Continuous (fourMarkedCuspGap y) := by
  have h₁ : Continuous (fun z : ℝ => 1 + Real.exp ((z - y) / 2)) := by fun_prop
  have h₂ : Continuous (fun z : ℝ => 1 + Real.exp ((z + y) / 2)) := by fun_prop
  exact (h₁.inv₀ (fun _ => (add_pos one_pos (Real.exp_pos _)).ne')).add
    (h₂.inv₀ (fun _ => (add_pos one_pos (Real.exp_pos _)).ne'))

/-- The integral of the actual cusp kernel, with the physical twist weight,
is the derivative of the geodesic-boundary moment at zero. -/
theorem fourMarkedCuspGap_firstMoment (y : ℝ) :
    (∫ z in Ioi (0 : ℝ), z * fourMarkedCuspGap y z) = y ^ 2 / 2 + 2 * Real.pi ^ 2 / 3 := by
  let F := fun x z : ℝ => z * fourMarkedBoundaryGap x y z
  let G := fun x z : ℝ => z * gapSlope x y z
  let B := fun z : ℝ => (2 * Real.exp ((1 + |y|) / 2)) * (z * Real.exp (-(1 / 2) * z))
  let ν := (volume : Measure ℝ).restrict (Ioi 0)
  have hF (x : ℝ) : AEStronglyMeasurable (F x) ν :=
    (measurable_id.mul (fourMarkedBoundaryGap_measurable x y)).aestronglyMeasurable
  have h0 : F 0 = 0 := by
    funext z
    simp only [F, fourMarkedBoundaryGap_eq_gapLogarithms, neg_zero, Pi.zero_apply]
    ring
  have hG : AEStronglyMeasurable (G 0) ν := by
    have hc : Continuous (G 0) := by
      simp only [G, gapSlope_zero]
      exact continuous_id.mul (cuspKernel_continuous y)
    exact hc.aestronglyMeasurable
  have hB : Integrable B ν := by
    have h : IntegrableOn (fun z : ℝ => z * Real.exp (-(1 / 2) * z)) (Ioi 0) := by
      simpa only [Real.rpow_one] using integrableOn_rpow_mul_exp_neg_mul_rpow
        (s := 1) (p := 1) (b := 1 / 2) (by norm_num) (by norm_num) (by norm_num)
    exact h.const_mul _
  have hD : ∀ᵐ z ∂ν, ∀ x ∈ Ioo (-1 : ℝ) 1, ‖G x z‖ ≤ B z := by
    filter_upwards [ae_restrict_mem measurableSet_Ioi] with z hz
    intro x hx
    have hz' := (mem_Ioi.mp hz).le
    change ‖z * gapSlope x y z‖ ≤ _
    rw [Real.norm_eq_abs, abs_mul, abs_of_nonneg hz']
    exact (mul_le_mul_of_nonneg_left (slope_bound hx y z) hz').trans (le_of_eq (by unfold B; ring))
  have hI : Integrable (F 0) ν := by rw [h0]; exact integrable_zero _ _ _
  have hd := (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (Ioo_mem_nhds (by norm_num : (-1 : ℝ) < 0) (by norm_num : (0 : ℝ) < 1))
    (Eventually.of_forall hF) hI hG hD hB
    (Eventually.of_forall fun z x _ => (gap_hasDerivAt x y z).const_mul z)).2
  have he : (fun x => ∫ z, F x z ∂ν) =
      fun x => x * (x ^ 2 / 6 + y ^ 2 / 2 + 2 * Real.pi ^ 2 / 3) :=
    funext fun x => fourMarkedBoundaryGap_firstMoment x y
  rw [he] at hd
  have hp := (hasDerivAt_id' (0 : ℝ)).mul
    (((((hasDerivAt_id' (0 : ℝ)).pow 2).div_const 6).add_const (y ^ 2 / 2)).add_const
      (2 * Real.pi ^ 2 / 3))
  simpa only [ν, G, gapSlope_zero, one_mul, zero_mul, add_zero, Pi.pow_apply,
    zero_pow (by decide : 2 ≠ 0), zero_div, zero_add] using hd.unique hp

end WP.V5.GenuineChildCut

end

/-! The same normalized first moment applies at a geodesic base and at a cusp. -/

noncomputable section
set_option autoImplicit false
set_option backward.isDefEq.respectTransparency.types false

open Set MeasureTheory
open scoped ENNReal

namespace WP.V5.GenuineChildCut

/-- Use the derivative for a distinguished cusp and divide by the
distinguished physical length for a geodesic boundary. -/
def fourMarkedNormalizedGap (x y z : ℝ) : ℝ :=
  if x = 0 then fourMarkedCuspGap y z else fourMarkedBoundaryGap x y z / x

theorem fourMarkedNormalizedGap_measurable (x y : ℝ) :
    Measurable (fourMarkedNormalizedGap x y) := by
  unfold fourMarkedNormalizedGap
  by_cases h : x = 0
  · simp only [ite_eq_left h]
    exact (cuspKernel_continuous y).measurable
  · simp only [ite_eq_right h]
    exact (fourMarkedBoundaryGap_measurable x y).div_const x

theorem fourMarkedNormalizedGap_nonneg (x y z : ℝ) (hx : 0 ≤ x) :
    0 ≤ fourMarkedNormalizedGap x y z := by
  unfold fourMarkedNormalizedGap
  split
  · unfold fourMarkedCuspGap
    positivity
  · exact div_nonneg (fourMarkedBoundaryGap_nonneg x y z hx) hx

/-- Exact internal-length moment of the normalized boundary kernel. -/
theorem fourMarkedNormalizedGap_firstMoment (x y : ℝ) :
    (∫ z in Ioi (0 : ℝ), z * fourMarkedNormalizedGap x y z) =
      x ^ 2 / 6 + y ^ 2 / 2 + 2 * Real.pi ^ 2 / 3 := by
  by_cases h : x = 0
  · subst x
    simpa [fourMarkedNormalizedGap] using fourMarkedCuspGap_firstMoment y
  · simp only [fourMarkedNormalizedGap, ite_eq_right h, ← mul_div_assoc]
    rw [integral_div, fourMarkedBoundaryGap_firstMoment, mul_div_cancel_left₀ _ h]

/-- Sum the three genuine distinguished-boundary moments, including
the derivative at the cusp face, in the four-point normalization. -/
theorem fourMarkedNormalizedGap_sum_firstMoments (L : Fin 4 → ℝ) :
    (∑ i : Fin 3, ∫ z in Ioi (0 : ℝ), z * fourMarkedNormalizedGap (L 0) (L i.succ) z) =
      2 * Real.pi ^ 2 + ∑ j, L j ^ 2 / 2 := by
  simp_rw [fourMarkedNormalizedGap_firstMoment]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  ring

end WP.V5.GenuineChildCut

end
