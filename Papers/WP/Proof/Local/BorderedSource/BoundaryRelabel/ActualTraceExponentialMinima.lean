import Mathlib.Analysis.SpecialFunctions.ExpDeriv
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Papers.WP.Proof.Local.BorderedSource.BoundaryRelabel.ActualTwistCentreContinuity

/-! A true axial trace along an original one- or two-crossing twist fibre
with both exponential coefficients has one exact strict length minimum. -/

noncomputable section
set_option autoImplicit false

open Set Filter Topology

namespace WP.V5.BoundaryRelabelProposal

private def traceExponential (a b c t : ℝ) : ℝ := a * Real.exp t + b * Real.exp (-t) + c

private theorem continuous_traceExponential (a b c : ℝ) :
    Continuous (traceExponential a b c) := by
  unfold traceExponential
  fun_prop

private theorem traceExponential_first_nonnegative (a b c : ℝ)
    (hPos : ∀ t : ℝ, 0 < traceExponential a b c t) : 0 ≤ a := by
  have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 (0 : ℝ)) :=
    Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
  have hA : Tendsto (fun _ : ℝ => a) atTop (𝓝 a) := tendsto_const_nhds
  have hB : Tendsto (fun _ : ℝ => b) atTop (𝓝 b) := tendsto_const_nhds
  have hC : Tendsto (fun _ : ℝ => c) atTop (𝓝 c) := tendsto_const_nhds
  have hLim : Tendsto (fun t : ℝ => a + b * (Real.exp (-t)) ^ 2 + c * Real.exp (-t))
      atTop (𝓝 a) := by
    simpa using (hA.add (hB.mul (hExp.pow 2))).add (hC.mul hExp)
  apply ge_of_tendsto hLim
  filter_upwards [] with t
  have hPair : Real.exp t * Real.exp (-t) = 1 := by
    rw [← Real.exp_add, add_neg_cancel, Real.exp_zero]
  have hEq : a + b * Real.exp (-t) ^ 2 + c * Real.exp (-t) =
      traceExponential a b c t * Real.exp (-t) := by
    unfold traceExponential
    rw [add_mul, add_mul, mul_assoc a, hPair, mul_one, pow_two, mul_assoc b]
  rw [hEq]
  exact mul_nonneg (hPos t).le (Real.exp_pos _).le

private theorem traceExponential_strict_centre_of_pos (a b c : ℝ)
    (ha : 0 < a) (hb : 0 < b) :
    ∃ t : ℝ, StrictAntiOn (traceExponential a b c) (Iic t) ∧
      StrictMonoOn (traceExponential a b c) (Ici t) := by
  let r := Real.sqrt (b / a)
  let t₀ := Real.log r
  have hr : 0 < r := Real.sqrt_pos.2 (div_pos hb ha)
  have hSq : r ^ 2 = b / a := Real.sq_sqrt (div_nonneg hb.le ha.le)
  have hR : Real.exp t₀ = r := Real.exp_log hr
  have hB : b = a * r ^ 2 := by rw [hSq, mul_comm, div_mul_cancel₀ b ha.ne']
  have hDiff (s t : ℝ) :
      traceExponential a b c t - traceExponential a b c s =
        (Real.exp t - Real.exp s) * (a - b / (Real.exp s * Real.exp t)) := by
    unfold traceExponential
    rw [Real.exp_neg, Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    ring
  refine ⟨t₀, ?_, ?_⟩
  · intro s hs t ht hst
    have hs' : Real.exp s < Real.exp t := Real.exp_lt_exp.mpr hst
    have ht' : Real.exp t ≤ r := hR ▸ (Real.exp_le_exp.mpr ht)
    have hp : Real.exp s * Real.exp t < r ^ 2 := by
      rw [pow_two]
      calc
        Real.exp s * Real.exp t < Real.exp t * Real.exp t :=
          mul_lt_mul_of_pos_right hs' (Real.exp_pos _)
        _ ≤ r * r := mul_le_mul ht' ht' (Real.exp_pos _).le hr.le
    have hCoeff : a - b / (Real.exp s * Real.exp t) < 0 := by
      apply sub_neg.mpr
      apply (lt_div_iff₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
      rw [hB]
      exact mul_lt_mul_of_pos_left hp ha
    apply sub_neg.mp
    rw [hDiff]
    exact mul_neg_of_pos_of_neg (sub_pos.mpr hs') hCoeff
  · intro s hs t ht hst
    have hs' : r ≤ Real.exp s := hR ▸ (Real.exp_le_exp.mpr hs)
    have ht' : Real.exp s < Real.exp t := Real.exp_lt_exp.mpr hst
    have hp : r ^ 2 < Real.exp s * Real.exp t := by
      rw [pow_two]
      calc
        r * r ≤ Real.exp s * Real.exp s := mul_le_mul hs' hs' hr.le (Real.exp_pos _).le
        _ < Real.exp s * Real.exp t := mul_lt_mul_of_pos_left ht' (Real.exp_pos _)
    have hCoeff : 0 < a - b / (Real.exp s * Real.exp t) := by
      apply sub_pos.mpr
      apply (div_lt_iff₀ (mul_pos (Real.exp_pos _) (Real.exp_pos _))).mpr
      rw [hB]
      exact mul_lt_mul_of_pos_left hp ha
    apply sub_pos.mp
    rw [hDiff]
    exact mul_pos (sub_pos.mpr ht') hCoeff

/-- Both nonzero exponential terms and absence of a zero trace force the
actual absolute trace to decrease and increase strictly around one center. -/
theorem abs_trace_two_exponentials_has_strict_centre (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hTrace : ∀ t : ℝ, a * Real.exp t + b * Real.exp (-t) + c ≠ 0) :
    ∃ t : ℝ,
      StrictAntiOn (fun t : ℝ => |a * Real.exp t + b * Real.exp (-t) + c|) (Iic t) ∧
      StrictMonoOn (fun t : ℝ => |a * Real.exp t + b * Real.exp (-t) + c|) (Ici t) := by
  have hPositive (a' b' c' : ℝ) (ha' : a' ≠ 0) (hb' : b' ≠ 0)
      (hn : ∀ t : ℝ, traceExponential a' b' c' t ≠ 0)
      (h0 : 0 < traceExponential a' b' c' 0) :
      ∃ t : ℝ, StrictAntiOn (fun s : ℝ => |traceExponential a' b' c' s|) (Iic t) ∧
        StrictMonoOn (fun s : ℝ => |traceExponential a' b' c' s|) (Ici t) := by
    have hPos (t : ℝ) : 0 < traceExponential a' b' c' t := by
      by_contra! hle
      have hRange := isPreconnected_range (continuous_traceExponential a' b' c')
      obtain ⟨s, hs⟩ := hRange.ordConnected.out (mem_range_self t) (mem_range_self 0)
        ⟨hle, h0.le⟩
      exact hn s hs
    have hA := lt_of_le_of_ne (traceExponential_first_nonnegative a' b' c' hPos) ha'.symm
    have hSwap (t : ℝ) : 0 < traceExponential b' a' c' t := by
      simpa [traceExponential, add_comm] using hPos (-t)
    have hB := lt_of_le_of_ne (traceExponential_first_nonnegative b' a' c' hSwap) hb'.symm
    simpa only [abs_of_pos (hPos _)] using traceExponential_strict_centre_of_pos a' b' c' hA hB
  rcases lt_or_gt_of_ne (hTrace 0) with hneg | hpos
  · have hNeg (t : ℝ) : traceExponential (-a) (-b) (-c) t = -traceExponential a b c t := by
      unfold traceExponential
      ring
    have hn (t : ℝ) : traceExponential (-a) (-b) (-c) t ≠ 0 := by
      rw [hNeg]
      exact neg_ne_zero.mpr (hTrace t)
    have h0 : 0 < traceExponential (-a) (-b) (-c) 0 := by
      rw [hNeg]
      exact neg_pos.mpr hneg
    change ∃ t : ℝ, StrictAntiOn (fun s : ℝ => |traceExponential a b c s|) (Iic t) ∧
      StrictMonoOn (fun s : ℝ => |traceExponential a b c s|) (Ici t)
    simpa only [hNeg, abs_neg] using
      hPositive (-a) (-b) (-c) (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb) hn h0
  · exact hPositive a b c ha hb hTrace hpos

/-- Both nonzero exponential terms and absence of a zero trace force one
strict global minimum of the actual absolute trace on the whole line. -/
theorem abs_trace_two_exponentials_has_unique_minimum (a b c : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0)
    (hTrace : ∀ t : ℝ, a * Real.exp t + b * Real.exp (-t) + c ≠ 0) :
    ∃! t : ℝ, ∀ s : ℝ,
      |a * Real.exp t + b * Real.exp (-t) + c| ≤ |a * Real.exp s + b * Real.exp (-s) + c| := by
  obtain ⟨_, hL, hR⟩ := abs_trace_two_exponentials_has_strict_centre a b c ha hb hTrace
  exact is_unique_minimum_of_strict_twist_centre hL hR

/-- For an actual one-crossing axial trace, the uniform trace gap gives
both sides of its strict physical center. -/
theorem abs_trace_one_crossing_has_strict_centre (a b : ℝ)
    (hTrace : ∀ t : ℝ, 2 ≤ |a * Real.exp t + b * Real.exp (-t)|) :
    ∃ t : ℝ,
      StrictAntiOn (fun s : ℝ => |a * Real.exp s + b * Real.exp (-s)|) (Iic t) ∧
      StrictMonoOn (fun s : ℝ => |a * Real.exp s + b * Real.exp (-s)|) (Ici t) := by
  have hFirst (u v : ℝ) (h : ∀ t : ℝ, 2 ≤ |u * Real.exp t + v * Real.exp (-t)|) : u ≠ 0 := by
    rintro rfl
    have hExp : Tendsto (fun t : ℝ => Real.exp (-t)) atTop (𝓝 (0 : ℝ)) :=
      Real.tendsto_exp_atBot.comp tendsto_neg_atTop_atBot
    have hLim : Tendsto (fun t : ℝ => |v * Real.exp (-t)|) atTop (𝓝 (0 : ℝ)) := by
      simpa only [mul_zero, abs_zero] using (tendsto_const_nhds.mul hExp).abs
    have hBad := ge_of_tendsto hLim (.of_forall fun t => by
      simpa only [zero_mul, zero_add] using h t)
    norm_num at hBad
  have ha := hFirst a b hTrace
  have hb := hFirst b a (fun t => by simpa only [neg_neg, add_comm] using hTrace (-t))
  have hn (t : ℝ) : a * Real.exp t + b * Real.exp (-t) + 0 ≠ 0 := by
    rw [add_zero]
    intro h
    have hh := hTrace t
    rw [h, abs_zero] at hh
    norm_num at hh
  simpa only [add_zero] using abs_trace_two_exponentials_has_strict_centre a b 0 ha hb hn

/-- For an actual one-crossing axial trace, the uniform trace gap itself
rules out a missing exponential coefficient. -/
theorem abs_trace_one_crossing_has_unique_minimum (a b : ℝ)
    (hTrace : ∀ t : ℝ, 2 ≤ |a * Real.exp t + b * Real.exp (-t)|) :
    ∃! t : ℝ, ∀ s : ℝ, |a * Real.exp t + b * Real.exp (-t)| ≤
      |a * Real.exp s + b * Real.exp (-s)| := by
  obtain ⟨_, hL, hR⟩ := abs_trace_one_crossing_has_strict_centre a b hTrace
  exact is_unique_minimum_of_strict_twist_centre hL hR

end WP.V5.BoundaryRelabelProposal
