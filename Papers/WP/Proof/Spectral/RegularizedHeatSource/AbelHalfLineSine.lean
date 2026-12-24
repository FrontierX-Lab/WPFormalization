import Mathlib.Analysis.SpecialFunctions.Trigonometric.Cotangent
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds
import Mathlib.Analysis.SpecialFunctions.Trigonometric.DerivHyp
import Mathlib.Analysis.SpecialFunctions.ImproperIntegrals
import Mathlib.MeasureTheory.Integral.Gamma
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! The real half-line sine transform that supplies the Abel identity density. -/

noncomputable section
set_option autoImplicit false

namespace WP.V5.Stage1.RegularizedHeat

open MeasureTheory Set
open scoped Topology

private def halfInteger (n : ℕ) : ℝ := n + 1/2

private theorem halfInteger_pos (n : ℕ) : 0 < halfInteger n := by
  unfold halfInteger
  positivity

private theorem summable_halfInteger_inv_sq : Summable fun n : ℕ => (halfInteger n ^ 2)⁻¹ := by
  have h : Summable (fun n : ℕ => ((n : ℝ) ^ 2)⁻¹) :=
    Real.summable_nat_pow_inv.mpr (by decide : 1 < (2 : ℕ))
  have hs : Summable (fun n : ℕ => (((n : ℝ)+1)^2)⁻¹) := by
    exact_mod_cast (summable_nat_add_iff 1).2 h
  have h' := hs.mul_left 4
  apply h'.of_norm_bounded
  intro n
  have ha := halfInteger_pos n
  have hn : 0 < (n : ℝ)+1 := by positivity
  rw [Real.norm_eq_abs, abs_of_nonneg (by positivity : 0 ≤ (halfInteger n^2)⁻¹)]
  field_simp
  have hn0 : 0 ≤ (n : ℝ) := Nat.cast_nonneg n
  unfold halfInteger
  nlinarith

private theorem halfInteger_cot_density (r : ℝ) :
    2 * (∑' n : ℕ, r / (halfInteger n^2 + r^2)) = Real.pi * Real.tanh (Real.pi*r) := by
  let z : ℂ := (1/2 : ℂ) + (r : ℂ)*Complex.I
  let a : ℕ → ℝ := fun n => -r / (halfInteger n^2 + r^2)
  have ha : Summable a := by
    apply (summable_halfInteger_inv_sq.mul_left |r|).of_norm_bounded
    intro n
    have hq : 0 < halfInteger n^2 := sq_pos_of_pos (halfInteger_pos n)
    simp only [a, Real.norm_eq_abs, abs_div, abs_neg,
      abs_of_pos (by positivity : 0 < halfInteger n^2+r^2)]
    rw [← div_eq_mul_inv]
    exact div_le_div_of_nonneg_left (abs_nonneg _) hq (le_add_of_nonneg_right (sq_nonneg r))
  have hz : z ∈ Complex.integerComplement := by
    change z ∉ Set.range (Int.cast : ℤ → ℂ)
    rintro ⟨k,hk⟩
    have hk' : (k:ℝ) = 1/2 := by
      simpa [z, Complex.div_re] using congrArg Complex.re hk
    have hki : (2:ℤ)*k = 1 := by exact_mod_cast (show (2:ℝ)*(k:ℝ)=1 by linarith)
    omega
  have him (b : ℝ) : (1 / ((b : ℂ) + (r : ℂ)*Complex.I)).im = -r/(b^2+r^2) := by
    rw [one_div, Complex.inv_im]
    simp [Complex.normSq_apply, pow_two]
  have hz0 : (1/z).im = a 0 := by
    convert him (1/2) using 2 <;> simp [z, halfInteger]
  have hterm (n : ℕ) : (cotTerm z n).im = a n + a (n+1) := by
    have hsub : z - ((n : ℂ)+1) = (((-(halfInteger n)):ℝ) : ℂ) + (r:ℂ)*Complex.I := by
      push_cast [halfInteger, z]
      ring
    have hadd : z + ((n : ℂ)+1) = (halfInteger (n+1) : ℂ) + (r:ℂ)*Complex.I := by
      push_cast [halfInteger, z]
      ring
    change (1/(z-((n:ℂ)+1)) + 1/(z+((n:ℂ)+1))).im = _
    rw [Complex.add_im, hsub, hadd, him, him]
    simp [a]
  have hcot : (Real.pi * Complex.cot ((Real.pi:ℂ)*z)).im =
      -(Real.pi * Real.tanh (Real.pi*r)) := by
    have harg : (Real.pi:ℂ)*z = (Real.pi:ℂ)/2 + ((Real.pi*r:ℝ):ℂ)*Complex.I := by
      push_cast [z]
      ring
    rw [harg, Complex.cot_eq_cos_div_sin, Complex.cos_add, Complex.sin_add,
      Complex.cos_pi_div_two, Complex.sin_pi_div_two, zero_mul, one_mul, zero_sub, zero_mul,
      add_zero, Complex.sin_mul_I, Complex.cos_mul_I]
    rw [neg_div, mul_div_right_comm, one_mul, ← Complex.tanh_eq_sinh_div_cosh,
      ← Complex.ofReal_tanh]
    simp [-Complex.ofReal_tanh]
  have hser := congrArg Complex.im (cot_series_rep' hz)
  change (Real.pi * Complex.cot ((Real.pi:ℂ)*z)).im - (1/z).im =
      Complex.imCLM (∑' n : ℕ, cotTerm z n) at hser
  rw [hcot, hz0, Complex.imCLM.map_tsum (summable_cotTerm hz)] at hser
  simp only [Complex.imCLM_apply, hterm] at hser
  have htail : Summable (fun n => a (n+1)) := (summable_nat_add_iff 1).2 ha
  rw [ha.tsum_add htail] at hser
  have hsplit : a 0 + (∑' n : ℕ, a (n+1)) = ∑' n : ℕ, a n := by
    exact ha.tsum_eq_zero_add.symm
  have ha' : (∑' n : ℕ, a n) = -(∑' n : ℕ, r/(halfInteger n^2+r^2)) := by
    simp only [a, neg_div, tsum_neg]
  linarith

private theorem exp_halfInteger_series (u : ℝ) (hu : 0 < u) :
    HasSum (fun n : ℕ => 2 * Real.exp (-(halfInteger n) * u)) (Real.sinh (u/2))⁻¹ := by
  have he : Real.exp (-u) < 1 := by simpa using Real.exp_lt_exp.mpr (neg_lt_zero.mpr hu)
  have h := (hasSum_geometric_of_lt_one (Real.exp_pos (-u)).le he).mul_left
    (2 * Real.exp (-(u/2)))
  convert h using 1
  · ext n
    rw [← Real.exp_nat_mul, mul_assoc, ← Real.exp_add]
    congr 2
    unfold halfInteger
    ring
  · rw [Real.sinh_eq]
    have he2 : Real.exp (-(u/2)) * Real.exp (-(u/2)) = Real.exp (-u) := by
      rw [← Real.exp_add]
      congr 1
      ring
    have he3 : Real.exp (-(u/2)) * Real.exp (u/2) = 1 := by
      rw [← Real.exp_add, neg_add_cancel, Real.exp_zero]
    have hp : 0 < Real.sinh (u/2) := Real.sinh_pos_iff.2 (by positivity)
    rw [Real.sinh_eq] at hp
    have hp' : 0 < Real.exp (u/2) - Real.exp (-(u/2)) := by linarith
    field_simp [(sub_pos.mpr he).ne', hp'.ne']
    nlinarith

private theorem integrableOn_halfLine_exp_first_moment (a : ℝ) (ha : 0 < a) :
    IntegrableOn (fun u : ℝ => u * Real.exp (-a*u)) (Ioi 0) := by
  have h : IntegrableOn (fun u : ℝ => Real.exp (-u) * u) (Ioi 0) := by
    simpa [show (2:ℝ)-1=1 by norm_num, Real.rpow_one] using
      Real.GammaIntegral_convergent (s := 2) (by norm_num)
  have h' := (integrableOn_Ioi_comp_mul_left_iff _ 0 ha).2 (by simpa using h)
  have heq : (fun u : ℝ => a⁻¹ * (Real.exp (-(a*u)) * (a*u))) =
      (fun u : ℝ => u * Real.exp (-a*u)) := by
    ext u
    rw [neg_mul]
    field_simp
  rw [← heq]
  exact h'.const_mul a⁻¹

private theorem halfLine_exp_first_moment (a : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in Ioi 0, u*Real.exp (-a*u)) = (a^2)⁻¹ := by
  have h := Real.integral_rpow_mul_exp_neg_mul_Ioi (a := 2) (r := a) (by norm_num) ha
  have hG : Real.Gamma 2 = 1 := by
    convert Real.Gamma_nat_eq_factorial 1 using 1 <;> norm_num
  simpa [hG, show (2:ℝ)-1=1 by norm_num, Real.rpow_neg ha.le,
    Real.rpow_two, Real.rpow_one, neg_mul] using h

private theorem halfLine_exp_sin (a r : ℝ) (ha : 0 < a) :
    (∫ u : ℝ in Ioi 0, Real.exp (-a*u)*Real.sin (r*u)) = r/(a^2+r^2) := by
  let z : ℂ := -(a : ℂ) + (r : ℂ)*Complex.I
  have hz : z.re < 0 := by simpa [z] using ha
  have h := congrArg Complex.im (integral_exp_mul_complex_Ioi hz 0)
  have hInt := integral_im (integrableOn_exp_mul_complex_Ioi hz 0)
  change (∫ u : ℝ in Ioi 0, (Complex.exp (z * (u:ℂ))).im) =
    (∫ u : ℝ in Ioi 0, Complex.exp (z * (u:ℂ))).im at hInt
  rw [← hInt] at h
  have hin (u : ℝ) : (Complex.exp (z * (u : ℂ))).im = Real.exp (-a*u)*Real.sin (r*u) := by
    simp [Complex.exp_im, Complex.mul_re, Complex.mul_im, z]
  simp_rw [hin] at h
  rw [Complex.ofReal_zero, mul_zero, Complex.exp_zero, neg_div, one_div,
    Complex.neg_im, Complex.inv_im] at h
  simpa [z, Complex.normSq_apply, pow_two, neg_div] using h

/-- The sine transform of the hyperbolic cosecant on the positive half-line. -/
theorem original_abel_halfLine_sine (r : ℝ) :
    (∫ u : ℝ in Ioi 0, Real.sin (r*u)/Real.sinh (u/2)) = Real.pi * Real.tanh (Real.pi*r) := by
  let F : ℕ → ℝ → ℝ := fun n u => 2 * (Real.exp (-(halfInteger n) * u)*Real.sin (r*u))
  let μ := (volume : Measure ℝ).restrict (Ioi 0)
  have hpt (n : ℕ) (u : ℝ) (hu : 0 < u) :
      ‖F n u‖ ≤ (2* |r|)*(u*Real.exp (-(halfInteger n) * u)) := by
    simp only [F, Real.norm_eq_abs, abs_mul, abs_of_nonneg (by norm_num : (0:ℝ) ≤ 2),
      abs_of_pos (Real.exp_pos _)]
    have hs := Real.abs_sin_le_abs (x := r*u)
    rw [abs_mul, abs_of_pos hu] at hs
    calc
      2 * (Real.exp (-(halfInteger n) * u) * |Real.sin (r*u)|) ≤
          2 * (Real.exp (-(halfInteger n) * u) * (|r| * u)) := by gcongr
      _ = _ := by ring
  have hF (n : ℕ) : Integrable (F n) μ := by
    apply ((integrableOn_halfLine_exp_first_moment _ (halfInteger_pos n)).const_mul (2* |r|)).mono'
    · exact (show Continuous (F n) by dsimp [F]; fun_prop).aestronglyMeasurable
    · filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu using hpt n u hu
  have hNorm : Summable (fun n : ℕ => ∫ u, ‖F n u‖ ∂μ) := by
    apply (summable_halfInteger_inv_sq.mul_left (2* |r|)).of_norm_bounded
    intro n
    rw [Real.norm_eq_abs, abs_of_nonneg (integral_nonneg fun _ => norm_nonneg _),
      ← halfLine_exp_first_moment _ (halfInteger_pos n), ← integral_const_mul]
    exact integral_mono_ae (hF n).norm
      ((integrableOn_halfLine_exp_first_moment _ (halfInteger_pos n)).const_mul (2* |r|))
      (by
        filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
        exact hpt n u hu)
  have hSum := integral_tsum_of_summable_integral_norm hF hNorm
  have hval (n : ℕ) : (∫ u, F n u ∂μ) = 2 * (r/(halfInteger n^2+r^2)) := by
    dsimp only [F, μ]
    rw [integral_const_mul, halfLine_exp_sin _ _ (halfInteger_pos n)]
  have hval' : (∫ u, ∑' n, F n u ∂μ) =
      ∫ u : ℝ in Ioi 0, Real.sin (r*u)/Real.sinh (u/2) := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioi] with u hu
    have h := (exp_halfInteger_series u hu).mul_right (Real.sin (r*u))
    simpa only [F, mul_assoc, div_eq_mul_inv, mul_comm (Real.sin (r*u))] using h.tsum_eq
  rw [hval', show (fun n => ∫ u, F n u ∂μ) = _ from funext hval, tsum_mul_left,
    halfInteger_cot_density] at hSum
  exact hSum.symm

end WP.V5.Stage1.RegularizedHeat
