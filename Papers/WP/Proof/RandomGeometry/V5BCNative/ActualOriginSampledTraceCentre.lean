import Papers.WP.Proof.RandomGeometry.V5BCNative.ActualOriginTraceCentreReadout
import Mathlib.Analysis.SpecialFunctions.Arcosh

/-! The original one- and two-crossing transverse trace coefficients can
be read from its three actual full-cuff samples. -/

noncomputable section
set_option autoImplicit false
open Set Filter Topology

namespace WP.V5.Brownian.BC

/-- The sum and difference of the two physical coefficients from original
trace values at −L, 0 and L. -/
def actualOriginTraceCoefficientSamples (L rate tMinus tZero tPlus : ℝ) : ℝ × ℝ :=
  let u := Real.exp (rate*L)
  let v := Real.exp (-(rate*L))
  let S := (tPlus+tMinus-2*tZero)/(u+v-2)
  let D := (tPlus-tMinus)/(u-v)
  ((S+D)/2,(S-D)/2)

theorem actual_origin_exp_separated_samples (r : ℝ) (hr : 0 < r) :
    Real.exp r + Real.exp (-r) - 2 ≠ 0 ∧ Real.exp r - Real.exp (-r) ≠ 0 := by
  have h₁ : 1 < Real.exp r := by simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr hr
  have h₂ : Real.exp (-r) < 1 := by
    simpa only [Real.exp_zero] using Real.exp_lt_exp.mpr (neg_neg_of_pos hr)
  refine ⟨?_,(sub_pos.mpr (h₂.trans h₁)).ne'⟩
  have hP : 0 < (Real.exp r-1)^2 / Real.exp r :=
    div_pos (sq_pos_of_ne_zero (sub_pos.mpr h₁).ne') (Real.exp_pos _)
  have hE : Real.exp r + Real.exp (-r) - 2 = (Real.exp r-1)^2 / Real.exp r := by
    rw [Real.exp_neg]
    field_simp [Real.exp_ne_zero]
    ring
  exact (hE ▸ hP).ne'

/-- The genuine positive exponential coefficients are exactly reconstructed
from three original physical axial trace samples. -/
theorem actual_origin_trace_coefficients_eq_samples (L rate A B C : ℝ)
    (hL : 0 < L) (hr : 0 < rate) :
    let T (t : ℝ) := A*Real.exp (rate*t)+B*Real.exp (-(rate*t))+C
    actualOriginTraceCoefficientSamples L rate (T (-L)) (T 0) (T L) = (A,B) := by
  intro T
  obtain ⟨hs,hd⟩ := actual_origin_exp_separated_samples (rate*L) (mul_pos hr hL)
  let u := Real.exp (rate*L)
  let v := Real.exp (-(rate*L))
  have hS : T L+T (-L)-2*T 0 = (A+B)*(u+v-2) := by
    dsimp only [T,u,v]
    rw [mul_neg,neg_neg,mul_zero,neg_zero,Real.exp_zero]
    ring
  have hD : T L-T (-L) = (A-B)*(u-v) := by
    dsimp only [T,u,v]
    rw [mul_neg,neg_neg]
    ring
  let S := (T L+T (-L)-2*T 0)/(u+v-2)
  let D := (T L-T (-L))/(u-v)
  have hSum : S = A+B := (div_eq_iff hs).mpr hS
  have hDiff : D = A-B := (div_eq_iff hd).mpr hD
  change ((S+D)/2,(S-D)/2) = (A,B)
  rw [hSum,hDiff]
  exact Prod.ext (by ring) (by ring)

private theorem actual_origin_positive_trace_first_coefficient (a b c : ℝ)
    (hPos : ∀ t : ℝ, 0 < a*Real.exp t+b*Real.exp (-t)+c) : 0 ≤ a := by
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
    rw [←Real.exp_add,add_neg_cancel,Real.exp_zero]
  have he : a+b*(Real.exp (-t))^2+c*Real.exp (-t) =
      (a*Real.exp t+b*Real.exp (-t)+c)*Real.exp (-t) := by
    rw [add_mul,add_mul,mul_assoc a,hPair,mul_one,pow_two,mul_assoc b]
  rw [he]
  exact mul_nonneg (hPos t).le (Real.exp_pos _).le

/-- An original axial transverse word has a positive absolute trace
profile with the same rate and two strictly positive coefficients. -/
theorem actual_origin_absolute_trace_positive_coefficients (a b c rate : ℝ)
    (ha : a ≠ 0) (hb : b ≠ 0) (hr : 0 < rate)
    (hAx : ∀ t : ℝ, 2 < |a*Real.exp (rate*t)+b*Real.exp (-(rate*t))+c|) :
    ∃ A B C : ℝ, 0 < A ∧ 0 < B ∧
      ∀ t : ℝ, |a*Real.exp (rate*t)+b*Real.exp (-(rate*t))+c| =
        A*Real.exp (rate*t)+B*Real.exp (-(rate*t))+C := by
  let F (t : ℝ) := a*Real.exp (rate*t)+b*Real.exp (-(rate*t))+c
  have hF : Continuous F := by unfold F; fun_prop
  have hn (t : ℝ) : F t ≠ 0 := by
    intro h
    have ht : 2 < |F t| := hAx t
    rw [h,abs_zero] at ht
    norm_num at ht
  have hUniform (t : ℝ) : (0 < F t ↔ 0 < F 0) := by
    have hSet := (isPreconnected_range hF).ordConnected
    constructor
    · intro ht
      by_contra! h0
      obtain ⟨y,hy⟩ := hSet.out (mem_range_self 0) (mem_range_self t) ⟨h0,ht.le⟩
      exact hn y hy
    · intro h0
      by_contra! ht
      obtain ⟨y,hy⟩ := hSet.out (mem_range_self t) (mem_range_self 0) ⟨ht,h0.le⟩
      exact hn y hy
  have hCoef (a b c : ℝ) (ha : a ≠ 0) (hb : b ≠ 0)
      (h : ∀ t : ℝ, 0 < a*Real.exp (rate*t)+b*Real.exp (-(rate*t))+c) : 0 < a ∧ 0 < b := by
    have h' (s : ℝ) : 0 < a*Real.exp s+b*Real.exp (-s)+c := by
      have hs : rate*(s/rate) = s := by field_simp
      simpa only [hs] using h (s/rate)
    have h'' (s : ℝ) : 0 < b*Real.exp s+a*Real.exp (-s)+c := by
      simpa only [neg_neg,add_comm] using h' (-s)
    exact ⟨lt_of_le_of_ne (actual_origin_positive_trace_first_coefficient a b c h') ha.symm,
      lt_of_le_of_ne (actual_origin_positive_trace_first_coefficient b a c h'') hb.symm⟩
  rcases lt_or_gt_of_ne (hn 0) with h | h
  · have hNeg (t : ℝ) : F t < 0 := lt_of_le_of_ne (le_of_not_gt (fun ht =>
      h.not_gt ((hUniform t).mp ht))) (hn t)
    have hN (t : ℝ) : 0 < (-a)*Real.exp (rate*t)+(-b)*Real.exp (-(rate*t))-c := by
      have ht := neg_pos.mpr (hNeg t)
      convert ht using 1
      unfold F
      ring
    have hC := hCoef (-a) (-b) (-c) (neg_ne_zero.mpr ha) (neg_ne_zero.mpr hb)
      (by simpa only [sub_eq_add_neg] using hN)
    refine ⟨-a,-b,-c,hC.1,hC.2,fun t => ?_⟩
    change |F t| = _
    rw [abs_of_neg (hNeg t)]
    unfold F
    ring
  · have hPos (t : ℝ) : 0 < F t := (hUniform t).mpr h
    have hC := hCoef a b c ha hb hPos
    exact ⟨a,b,c,hC.1,hC.2,fun t => abs_of_pos (hPos t)⟩

/-- The original strict physical twist center can be read from just these
three marked trace samples, with the same normalization at rate 1 or 1/2. -/
theorem actual_origin_sampled_trace_centre (L rate A B C : ℝ)
    (hL : 0 < L) (hr : 0 < rate) (hA : 0 < A) (hB : 0 < B) :
    let T (t : ℝ) := A*Real.exp (rate*t)+B*Real.exp (-(rate*t))+C
    let p := actualOriginTraceCoefficientSamples L rate (T (-L)) (T 0) (T L)
    let o := Real.log (p.2/p.1)/(2*rate)
    ∀ t, t ≠ o → T o < T t := by
  intro T p o
  have hp : p = (A,B) := actual_origin_trace_coefficients_eq_samples L rate A B C hL hr
  dsimp only [o]
  rw [hp]
  exact actual_origin_trace_centre_readout A B C rate hA hB hr

end WP.V5.Brownian.BC
