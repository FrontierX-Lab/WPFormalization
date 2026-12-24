import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv
import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! An (L^2) solution of a constant-coefficient equation with nonpositive potential vanishes. -/

noncomputable section
set_option autoImplicit false

open Filter Set MeasureTheory
open scoped Topology

namespace WP.Analysis

private theorem half_line_nonzero_constant_not_integrable (a c : ℝ) (hc : c ≠ 0) :
    ¬ IntegrableOn (fun _ : ℝ => c) (Ioi a) := by
  intro h
  have hf := (integrable_const_iff_isFiniteMeasure hc).mp h
  have hUniv := hf.measure_univ_lt_top
  rw [Measure.restrict_apply_univ, Real.volume_Ioi] at hUniv
  exact lt_irrefl _ hUniv

private theorem half_line_affine_mode_eq_zero {v : ℝ → ℂ}
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hODE : ∀ t, deriv (deriv v) t = 0)
    (hL2 : IntegrableOn (fun t => ‖v t‖ ^ 2) (Ioi 0)) :
    v = 0 := by
  let w := deriv v 0
  have hDeriv (t : ℝ) : deriv v t = w := is_const_of_deriv_eq_zero hv' hODE t 0
  have hLine (t : ℝ) : HasDerivAt (fun t : ℝ => t • w) w t := by
    simpa only [id_eq, one_smul] using (hasDerivAt_id t).smul_const w
  have hDiff (t : ℝ) : HasDerivAt (fun t : ℝ => v t - t • w) 0 t := by
    simpa only [Pi.sub_def, hDeriv t, sub_self] using (hv t).hasDerivAt.sub (hLine t)
  have hAff (t : ℝ) : v t = v 0 + t • w := by
    have ht := is_const_of_deriv_eq_zero (fun x => (hDiff x).differentiableAt)
      (fun x => (hDiff x).deriv) t 0
    simpa only [zero_smul, sub_zero, sub_eq_iff_eq_add] using ht
  have hw : w = 0 := by
    by_contra hn
    have hp : 0 < ‖w‖ := norm_pos_iff.mpr hn
    let a := (‖v 0‖ + 1) / ‖w‖
    have ha : 0 < a := by positivity
    have hi := hL2.mono_set (Ioi_subset_Ioi ha.le)
    apply half_line_nonzero_constant_not_integrable a 1 one_ne_zero
    refine hi.mono' aestronglyMeasurable_const ?_
    filter_upwards [ae_restrict_mem (μ := (volume : Measure ℝ)) measurableSet_Ioi] with t ht
    have ht' : 0 ≤ t := ha.le.trans ht.le
    have hmul : ‖v 0‖ + 1 ≤ t * ‖w‖ := (div_le_iff₀ hp).mp ht.le
    have hnorm : t * ‖w‖ ≤ ‖v t‖ + ‖v 0‖ := by
      have h := norm_sub_le (v t) (v 0)
      rw [show v t - v 0 = t • w by rw [hAff]; abel, norm_smul, Real.norm_of_nonneg ht'] at h
      exact h
    have hOne : 1 ≤ ‖v t‖ := by linarith
    simpa only [norm_one, one_pow] using pow_le_pow_left₀ zero_le_one hOne 2
  have hV : v 0 = 0 := by
    by_contra hn
    apply half_line_nonzero_constant_not_integrable 0 (‖v 0‖ ^ 2) (by positivity)
    have hEq (t : ℝ) : v t = v 0 := by rw [hAff t, hw, smul_zero, add_zero]
    convert hL2 using 2
    exact congrArg (fun z : ℂ => ‖z‖ ^ 2) (hEq _).symm
  funext t
  rw [hAff t, hV, hw, smul_zero, zero_add]
  rfl

private theorem half_line_periodic_mode_eq_zero {v : ℝ → ℂ} {T : ℝ}
    (hT : 0 < T) (hP : Function.Periodic v T) (hv : Continuous v)
    (hL2 : IntegrableOn (fun t => ‖v t‖ ^ 2) (Ioi 0)) :
    v = 0 := by
  let f (t : ℝ) := ‖v t‖ ^ 2
  have hf : Continuous f := hv.norm.pow 2
  have hfP : Function.Periodic f T := hP.comp (fun z : ℂ => ‖z‖ ^ 2)
  have hfPos (t : ℝ) : 0 ≤ f t := sq_nonneg _
  funext r
  by_contra hR
  obtain ⟨n, hn⟩ := exists_nat_gt (-r / T)
  let a := r + n • T
  have ha : 0 < a := by
    rw [div_lt_iff₀ hT] at hn
    dsimp [a]
    rw [nsmul_eq_mul]
    linarith
  have hVa : v a = v r := (hP.nsmul n) r
  let q := ∫ t in a..a+T, f t
  have hq : 0 < q := by
    apply intervalIntegral.integral_pos (lt_add_of_pos_right a hT) hf.continuousOn
      (fun t _ => hfPos t)
    exact ⟨a, ⟨le_rfl, le_add_of_nonneg_right hT.le⟩,
      sq_pos_of_pos (norm_pos_iff.mpr (by rwa [hVa]))⟩
  let B := ∫ t in Ioi (0 : ℝ), f t
  obtain ⟨m, hm⟩ := exists_nat_gt (B / q)
  have hmq : B < m * q := (div_lt_iff₀ hq).mp hm
  have hmT : a ≤ a + (m : ℝ) * T := le_add_of_nonneg_right (by positivity)
  have hIntegral : (∫ t in a..a+(m : ℝ)*T, f t) = m*q := by
    simpa only [zsmul_eq_mul, Int.cast_natCast] using
      hfP.intervalIntegral_add_zsmul_eq (m : ℤ) a (fun s t => hf.intervalIntegrable s t)
  rw [← hIntegral, intervalIntegral.integral_of_le hmT] at hmq
  have hMono : (∫ t in Ioc a (a + (m : ℝ) * T), f t) ≤ B :=
    setIntegral_mono_set hL2 (Eventually.of_forall hfPos)
      (show Ioc a (a + (m : ℝ) * T) ⊆ Ioi 0 from fun _ ht => ha.trans ht.1).eventuallySubset
  exact (not_lt_of_ge hMono) hmq

private theorem harmonic_mode_periodic {v : ℝ → ℂ} {k : ℝ} (hk : 0 < k)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hODE : ∀ t, deriv (deriv v) t = (-k ^ 2) • v t) :
    Function.Periodic v (2 * Real.pi / k) := by
  let C (t : ℝ) := Real.cos (k*t) • v t - (Real.sin (k*t) / k) • deriv v t
  let S (t : ℝ) := Real.sin (k*t) • v t + (Real.cos (k*t) / k) • deriv v t
  have hc (t : ℝ) : HasDerivAt (fun t => Real.cos (k*t)) (-Real.sin (k*t) * k) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul k).cos
  have hs (t : ℝ) : HasDerivAt (fun t => Real.sin (k*t)) (Real.cos (k*t) * k) t := by
    simpa only [id_eq, mul_one] using ((hasDerivAt_id t).const_mul k).sin
  have hC (t : ℝ) : HasDerivAt C 0 t := by
    have hd := ((hc t).smul (hv t).hasDerivAt).sub
      (((hs t).div_const k).smul (hv' t).hasDerivAt)
    convert hd using 1
    rw [hODE]
    simp only [Complex.real_smul]
    push_cast
    field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne']
    ring
  have hS (t : ℝ) : HasDerivAt S 0 t := by
    have hd := ((hs t).smul (hv t).hasDerivAt).add
      (((hc t).div_const k).smul (hv' t).hasDerivAt)
    convert hd using 1
    rw [hODE]
    simp only [Complex.real_smul]
    push_cast
    field_simp [show (k : ℂ) ≠ 0 by exact_mod_cast hk.ne']
    ring
  have hConstC (t : ℝ) : C t = C 0 :=
    is_const_of_deriv_eq_zero (fun x => (hC x).differentiableAt) (fun x => (hC x).deriv) t 0
  have hConstS (t : ℝ) : S t = S 0 :=
    is_const_of_deriv_eq_zero (fun x => (hS x).differentiableAt) (fun x => (hS x).deriv) t 0
  have hPhase (t : ℝ) : v t = Real.cos (k*t) • C 0 + Real.sin (k*t) • S 0 := by
    rw [← hConstC t, ← hConstS t]
    unfold C S
    simp only [smul_sub, smul_add, smul_smul]
    rw [show Real.cos (k*t) * (Real.sin (k*t) / k) =
      Real.sin (k*t) * (Real.cos (k*t) / k) by ring]
    calc
      v t = (Real.cos (k*t) * Real.cos (k*t) + Real.sin (k*t) * Real.sin (k*t)) • v t := by
        rw [show Real.cos (k*t) * Real.cos (k*t) + Real.sin (k*t) * Real.sin (k*t) = 1 by
          simpa only [pow_two, add_comm] using Real.sin_sq_add_cos_sq (k*t), one_smul]
      _ = _ := by rw [add_smul]; abel
  intro t
  rw [hPhase (t + _), hPhase t, show k * (t + 2 * Real.pi / k) = k*t + 2*Real.pi by
    field_simp [hk.ne'], Real.cos_add_two_pi, Real.sin_add_two_pi]

/-- A mode with constant nonpositive potential cannot carry square-integrable
mass along the half-line. This includes the affine threshold solutions. -/
theorem half_line_mode_eq_zero_of_nonpositive {v : ℝ → ℂ} {q : ℝ} (hq : q ≤ 0)
    (hv : Differentiable ℝ v) (hv' : Differentiable ℝ (deriv v))
    (hODE : ∀ t, deriv (deriv v) t = q • v t)
    (hL2 : IntegrableOn (fun t => ‖v t‖ ^ 2) (Ioi 0)) :
    v = 0 := by
  rcases hq.eq_or_lt with rfl | hNeg
  · exact half_line_affine_mode_eq_zero hv hv' (by simpa only [zero_smul] using hODE) hL2
  · let k := Real.sqrt (-q)
    have hk : 0 < k := Real.sqrt_pos.mpr (neg_pos.mpr hNeg)
    have hSq : -k ^ 2 = q := by rw [Real.sq_sqrt (neg_nonneg.mpr hNeg.le), neg_neg]
    have hP := harmonic_mode_periodic hk hv hv' (by simpa only [hSq] using hODE)
    exact half_line_periodic_mode_eq_zero (by positivity) hP hv.continuous hL2

end WP.Analysis
