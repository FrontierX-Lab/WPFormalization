import Mathlib.Analysis.SpecialFunctions.Gaussian.GaussianIntegral
import Mathlib.Analysis.SpecialFunctions.Arcosh
import Mathlib.Analysis.SpecialFunctions.Arsinh
import Mathlib.MeasureTheory.Function.JacobianOneDim

/-! Gaussian identities for the exact normalization of the two-dimensional
time-one heat kernel. -/

noncomputable section
set_option autoImplicit false

open Real MeasureTheory Set Metric Filter
open scoped ENNReal Topology

namespace WP.V5.Spectral.PlanarCutoffs.TimeOne

theorem gaussian_tail (s : ℝ) :
    (∫ t in Ioi s, t * Real.exp (-t ^ 2 / 4)) = 2 * Real.exp (-s ^ 2 / 4) := by
  let f := fun t : ℝ => -2 * Real.exp (-t ^ 2 / 4)
  have hd (t : ℝ) (_ : t ∈ Ici s) : HasDerivAt f (t * Real.exp (-t ^ 2 / 4)) t := by
    have h := ((((hasDerivAt_id' t).pow 2).neg).div_const 4).exp.const_mul (-2)
    convert h using 1
    simp only [Pi.neg_apply, Pi.pow_apply, Nat.cast_ofNat]
    ring
  have hi : IntegrableOn (fun t : ℝ => t * Real.exp (-t ^ 2 / 4)) (Ioi s) volume := by
    refine (integrable_mul_exp_neg_mul_sq
      (by norm_num : (0 : ℝ) < 1 / 4)).integrableOn.congr_fun ?_ measurableSet_Ioi
    intro x _
    dsimp only
    ring_nf
  have hp := (tendsto_pow_atTop (n := 2) (by decide) (α := ℝ)).const_mul_atTop
    (by norm_num : (0 : ℝ) < 1 / 4)
  have ht : Tendsto f atTop (𝓝 0) := by
    have h1 := Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp hp)
    convert h1.const_mul (-2 : ℝ) using 1
    · ext t
      simp only [f, Function.comp_apply]
      ring_nf
    · ring
  rw [integral_Ioi_of_hasDerivAt_of_tendsto' hd hi ht]
  unfold f
  ring

theorem gaussian_cosh :
    (∫ t in Ioi (0 : ℝ), Real.cosh t * Real.exp (-t ^ 2)) =
      Real.exp (1 / 4) * Real.sqrt π / 2 := by
  let g := fun t : ℝ => Real.exp (-1 * t ^ 2)
  let f := fun t : ℝ => g (t - 1 / 2)
  have hi : Integrable g := integrable_exp_neg_mul_sq zero_lt_one
  have hi' : Integrable f := hi.comp_sub_right _
  have hn : Integrable (fun t => f (-t)) := hi'.comp_neg
  have h (t : ℝ) : Real.cosh t * Real.exp (-t ^ 2) =
      Real.exp (1 / 4) / 2 * (f t + f (-t)) := by
    simp only [Real.cosh_eq, f, g]
    rw [div_mul_eq_mul_div, add_mul, div_mul_eq_mul_div, mul_add,
      ← Real.exp_add, ← Real.exp_add, ← Real.exp_add, ← Real.exp_add]
    ring_nf
  simp_rw [h]
  rw [integral_const_mul, integral_add hi'.integrableOn hn.integrableOn,
    integral_comp_neg_Ioi, neg_zero, ← compl_Ioi,
    integral_add_compl measurableSet_Ioi hi', show (∫ x, f x) = ∫ x, g x from
      integral_sub_right_eq_self g (1 / 2), show (∫ x, g x) = _ from integral_gaussian 1,
    div_one]
  ring

theorem gaussian_height :
    (∫ w in Ioi (0 : ℝ), Real.exp (-(Real.arcosh (1 + w ^ 2)) ^ 2 / 4)) =
      Real.sqrt 2 * (Real.exp (1 / 4) * Real.sqrt π / 2) := by
  let f := fun t : ℝ => Real.sqrt 2 * Real.sinh t
  have hp : (0 : ℝ) < Real.sqrt 2 := by positivity
  have hi : f '' Ioi 0 = Ioi 0 := by
    ext x
    constructor
    · rintro ⟨t,ht,rfl⟩
      exact mul_pos hp (Real.sinh_pos_iff.mpr ht)
    · intro hx
      refine ⟨Real.arsinh (x / Real.sqrt 2), Real.arsinh_pos_iff.mpr (div_pos hx hp),?_⟩
      unfold f
      rw [Real.sinh_arsinh,mul_div_cancel₀ _ hp.ne']
  have hm : MonotoneOn f (Ioi 0) := fun _ _ _ _ h =>
    mul_le_mul_of_nonneg_left (Real.sinh_le_sinh.mpr h) hp.le
  have hd (t : ℝ) (_ : t ∈ Ioi (0 : ℝ)) :
      HasDerivWithinAt f (Real.sqrt 2 * Real.cosh t) (Ioi 0) t :=
    ((Real.hasDerivAt_sinh _).const_mul _).hasDerivWithinAt
  rw [← hi, integral_image_eq_integral_deriv_smul_of_monotoneOn measurableSet_Ioi hd hm,
    ← gaussian_cosh, ← integral_const_mul]
  refine setIntegral_congr_fun measurableSet_Ioi ?_
  intro t ht
  change 0 < t at ht
  have hc : 1 + f t ^ 2 = Real.cosh (2 * t) := by
    rw [Real.cosh_two_mul,Real.cosh_sq]
    unfold f
    rw [mul_pow,Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)]
    ring
  dsimp only
  rw [hc,Real.arcosh_cosh (by positivity),smul_eq_mul]
  ring_nf

end WP.V5.Spectral.PlanarCutoffs.TimeOne
