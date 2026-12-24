/-
Copyright (c) 2026. All rights reserved.
Released under Apache 2.0 license as described in the file LICENSE.
Authors: boring
-/
import Papers.WP.Proof.Analysis.Painleve.CCH.StableSectorCanonical
import Mathlib.Analysis.Calculus.ParametricIntegral
import Mathlib.Topology.MetricSpace.Contracting

/-! Integrable quantitative horizontal majorants for the genuine stable equation. -/

noncomputable section

namespace WP.Analysis.PainleveSectorStable

open Set Filter MeasureTheory Complex
open scoped Topology

lemma horizontal_norm_sum {z : ℂ} (hz : 0 ≤ z.re) {t : ℝ} (ht : 0 ≤ t) :
    ‖z‖ + t ≤ 2 * ‖z + (t : ℂ)‖ := by
  have h1 := norm_le_horizontal_add hz ht
  have h2 := Complex.re_le_norm (z + (t : ℂ))
  simp only [Complex.add_re, Complex.ofReal_re] at h2
  linarith

lemma horizontal_inv_square {z : ℂ} (hz : 0 ≤ z.re) (hz0 : z ≠ 0)
    {t : ℝ} (ht : 0 ≤ t) :
    1 / ‖z + (t : ℂ)‖ ^ 2 ≤ 4 / (‖z‖ + t) ^ 2 := by
  have hn : 0 < ‖z‖ := norm_pos_iff.mpr hz0
  have hs : 0 < ‖z‖ + t := by positivity
  have hz' : 0 < ‖z + (t : ℂ)‖ := hn.trans_le (norm_le_horizontal_add hz ht)
  have hh := horizontal_norm_sum hz ht
  apply (div_le_div_iff₀ (sq_pos_of_pos hz') (sq_pos_of_pos hs)).mpr
  nlinarith

lemma complex_norm_sqrt (z : ℂ) : ‖Complex.sqrt z‖ = Real.sqrt ‖z‖ := by
  have hs : Complex.sqrt z ^ 2 = z := Complex.cpow_nat_inv_pow z (by norm_num)
  have hn := congrArg norm hs
  simp only [norm_pow] at hn
  have hr := Real.sq_sqrt (norm_nonneg z)
  nlinarith [norm_nonneg (Complex.sqrt z), Real.sqrt_nonneg ‖z‖]

lemma horizontal_inv_sqrt {R : ℝ} (hR : 0 < R) {z : ℂ}
    (hz : 0 ≤ z.re) (hr : R ≤ ‖z‖) {t : ℝ} (ht : 0 ≤ t) :
    ‖(Complex.sqrt (z + (t : ℂ)))⁻¹‖ ≤ (Real.sqrt R)⁻¹ := by
  rw [norm_inv, complex_norm_sqrt]
  have hroot : Real.sqrt R ≤ Real.sqrt ‖z + (t : ℂ)‖ :=
    Real.sqrt_le_sqrt (hr.trans (norm_le_horizontal_add hz ht))
  exact inv_anti₀ (Real.sqrt_pos.mpr hR) hroot

lemma horizontal_exp_bound {z : ℂ} (hz : 0 ≤ z.re) (t : ℝ) :
    ‖Complex.exp (-(z + (t : ℂ)))‖ ≤ Real.exp (-t) := by
  rw [Complex.norm_exp]
  simp only [Complex.neg_re, Complex.add_re, Complex.ofReal_re]
  exact Real.exp_le_exp.mpr (by linarith)

lemma greenKernel_nonneg {t : ℝ} (ht : 0 ≤ t) :
    0 ≤ (1 - Real.exp (-2 * t)) / 2 := by
  have he : Real.exp (-2 * t) ≤ 1 := Real.exp_le_one_iff.mpr (by linarith)
  linarith

lemma greenKernel_le_half (t : ℝ) : (1 - Real.exp (-2 * t)) / 2 ≤ 1 / 2 := by
  linarith [Real.exp_pos (-2 * t)]

lemma integrable_horizontal_inv_square {R : ℝ} (hR : 0 < R) :
    IntegrableOn (fun t : ℝ => 1 / (R + t) ^ 2) (Ioi 0) := by
  have h := integrableOn_add_rpow_Ioi_of_lt
    (a := (-2 : ℝ)) (c := 0) (m := R) (by norm_num) (by linarith)
  convert h using 1
  funext t
  rw [show (-2 : ℝ) = -(2 : ℕ) by norm_num, Real.rpow_neg_natCast]
  simp [zpow_neg, add_comm, one_div]

lemma integral_horizontal_inv_square {R : ℝ} (hR : 0 < R) :
    ∫ t : ℝ in Ioi 0, 1 / (R + t) ^ 2 = R⁻¹ := by
  have hd (t : ℝ) (ht : t ∈ Ici 0) :
      HasDerivAt (fun x : ℝ => -(R + x)⁻¹) (1 / (R + t) ^ 2) t := by
    have hn : R + t ≠ 0 := ne_of_gt (by linarith [ht.out])
    convert (((hasDerivAt_const t R).add (hasDerivAt_id t)).inv hn).neg using 1
    · funext x
      rfl
    · simp only [Pi.add_apply, id_eq, zero_add, neg_div, neg_neg]
  have hl : Tendsto (fun t : ℝ => -(R + t)⁻¹) atTop (𝓝 0) := by
    have ha : Tendsto (fun t : ℝ => R + t) atTop atTop :=
      tendsto_const_nhds.add_atTop tendsto_id
    have hb : Tendsto (fun t : ℝ => (R + t)⁻¹) atTop (𝓝 0) :=
      tendsto_inv_atTop_zero.comp ha
    simpa using hb.neg
  simpa using integral_Ioi_of_hasDerivAt_of_tendsto' hd
    (integrable_horizontal_inv_square hR) hl

lemma integrable_horizontal_exp : IntegrableOn (fun t : ℝ => Real.exp (-t)) (Ioi 0) := by
  simpa only [neg_mul, one_mul] using integrableOn_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0

lemma integral_horizontal_exp : ∫ t : ℝ in Ioi 0, Real.exp (-t) = 1 := by
  simpa only [neg_mul, one_mul, mul_zero, Real.exp_zero, neg_div, div_neg, one_div,
    inv_one, neg_neg] using integral_exp_mul_Ioi (by norm_num : (-1 : ℝ) < 0) 0

end WP.Analysis.PainleveSectorStable
